"""Run both pinned public Python checkers on the shared-format certificates."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
UPSTREAM = {
    "oliver/hwcert.py": "8dcbfa4651fc6697f69f5cef2df2fefc96f8e85c",
    "oliver/LICENSE": "d5732ec1d18c417ea22534a3bb804504abf04d82",
    "bartosz/highway.py": "ddae51faa80107fc2bdfa4930fea496dc8db7e64",
    "bartosz/LICENSE": "1fb72cb24e6b1ef72732eb75b8276215a06f6546",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def at_and_first_read(board, time):
    """Choose a site from the real road and recover when it is first read."""
    history = {}
    x, y = board["ant"]
    h = board["heading"]
    black = {tuple(point) for point in board["black"]}
    steps = ((0, 1), (1, 0), (0, -1), (-1, 0))
    for t in range(time):
        point = (x, y)
        history.setdefault(point, t)
        h = (h + (-1 if point in black else 1)) % 4
        black ^= {point}
        dx, dy = steps[h]
        x, y = x + dx, y + dy
    return [x, y], history.get((x, y), time)


def cli(tool, action, paths):
    return subprocess.run(
        [sys.executable, "-B", str(HERE / "upstream" / tool), action, *map(str, paths)],
        capture_output=True, text=True, encoding="utf-8", timeout=60,
    )


def checked_onsets(result, pattern):
    require(result.returncode == 0, result.stderr + result.stdout)
    return [int(value.replace(",", "")) for value in re.findall(pattern, result.stdout)]


def main():
    for path, expected in UPSTREAM.items():
        content = (HERE / "upstream" / path).read_bytes()
        blob = f"blob {len(content)}\0".encode() + content
        require(hashlib.sha1(blob).hexdigest() == expected, f"Upstream file differs: {path}")

    old_samples = [json.loads(line) for line in
                   (HERE.parent / "examples/samples.jsonl").read_text(encoding="utf-8").splitlines()]
    records = [(f"previous-{index}", {**row["start"], "T": row["T"], "shift": row["shift"]})
               for index, row in enumerate(old_samples, 1)]
    samples = json.loads((HERE / "samples.json").read_text(encoding="utf-8"))
    records.extend((row["name"], row["certificate"]) for row in samples)
    accepted = [(name, certificate, certificate["T"]) for name, certificate in records]
    exception = next(cert for name, cert in records if name == "stride-18-exception")
    for delta in (1, 104):
        accepted.append((f"later-T-{delta}", {**exception, "T": exception["T"] + delta}, exception["T"]))

    blank = {"ant": [0, 0], "heading": 0, "black": [], "T": 9977, "shift": [-2, -2]}
    accepted.extend([("blank", blank, 9977), ("off-road", {**blank, "black": [[240, -240]]}, 9977)])
    obstacle, hit = at_and_first_read(blank, blank["T"] + 40 * 104)
    require(hit > blank["T"] + 20 * 104, "late obstacle already encountered")
    rejected = [
        ("before-onset", {**exception, "T": exception["T"] - 1}),
        ("wrong-shift", {**exception, "shift": [-exception["shift"][0], exception["shift"][1]]}),
        ("late-obstacle", {**blank, "black": [obstacle]}),
    ]
    duplicates = {**records[0][1], "black": records[0][1]["black"] + [records[0][1]["black"][0]]}

    with tempfile.TemporaryDirectory(prefix="langton-interop-") as name:
        directory = Path(name)

        def save(label, certificate):
            path = directory / f"{label}.json"
            path.write_text(json.dumps(certificate) + "\n", encoding="utf-8")
            return path

        valid = [save(label, cert) for label, cert, _ in accepted]
        invalid = [(label, save(label, cert)) for label, cert in rejected]
        dup_file = save("duplicate", duplicates)
        for tool, pattern, declines_duplicates in (
            ("oliver/hwcert.py", r"after ([\d,]+) moves", True),
            ("bartosz/highway.py", r"begins at step (\d+)", False),
        ):
            expected = [onset for _, _, onset in accepted]
            require(checked_onsets(cli(tool, "check", valid), pattern) == expected, f"{tool}: onsets differ")
            for label, path in invalid:
                bad = cli(tool, "check", [path])
                require(bad.returncode == 1 and "Traceback" not in bad.stderr,
                        f"{tool}: wrong outcome for {label}\n{bad.stderr}{bad.stdout}")
            duplicate = cli(tool, "check", [dup_file])
            if declines_duplicates:
                require(duplicate.returncode == 1 and "lists a square twice" in duplicate.stderr,
                        f"{tool}: duplicate control")
            else:
                require(checked_onsets(duplicate, pattern) == [records[0][1]["T"]],
                        f"{tool}: duplicate control")
            for label, cert in [("blank", blank), ("stride-exception", exception)]:
                plain = save(f"make-{label}", {key: cert[key] for key in ("ant", "heading", "black")})
                made = cli(tool, "make", [plain])
                require(made.returncode == 0, made.stderr + made.stdout)
                reconstructed = json.loads(made.stdout)
                require(set(reconstructed) == set(cert), f"{tool}: make fields")
                require({tuple(point) for point in reconstructed["black"]} ==
                        {tuple(point) for point in cert["black"]}, f"{tool}: make board")
                for key in ("ant", "heading", "shift"):
                    require(reconstructed[key] == cert[key], f"{tool}: make {key}")
                generated = save(f"generated-{label}", reconstructed)
                require(checked_onsets(cli(tool, "check", [generated]), pattern) == [cert["T"]],
                        f"{tool}: made certificate onset")
            print(f"PASS {tool}: {len(valid)} accepted, {len(invalid)} rejected, two make/check round trips")
    print(f"PASS late obstacle {obstacle} first read at {hit} (T = {blank['T']})")
    print("Duplicate coordinate control: Oliver rejects, Bartosz deduplicates")


if __name__ == "__main__":
    main()
