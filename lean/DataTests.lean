import CaiData
import Std

/-!
Regression test for the data bridge. An independent mutable replay of base walks
checks every early classification and computes the 22 heads. No proof depends
on this program or on the computed numbers.
-/

open Langton

private def auditBase (initial : List Cell) (data : AdditionInput) : Except String Nat := do
  let cutoff := data.base.time
  if data.early.size != cutoff || data.heads.length != 22 then throw "length"
  let mut black : Std.HashSet Cell := Std.HashSet.ofList initial
  let mut first : Std.HashMap Cell Nat := {}
  let mut pos : Cell := (0, 0)
  let mut h := Heading.north
  let mut count := 0
  for i in [:cutoff] do
    let prior := first[pos]?
    match data.early[i]? with
    | none => throw "missing entry"
    | some .initiallyBlack =>
      if !initial.contains pos then throw "bad initial mark"
    | some (.previous j) =>
      if prior != some j || j >= i then throw "bad previous read"
    | some (.highway cert) =>
      if prior.isSome || initial.contains pos || cert.phase >= 104 then throw "bad fresh site"
      count := count + 1
    if prior.isNone then first := first.insert pos i
    let c := black.contains pos
    black := if c then black.erase pos else black.insert pos
    h := h.turn c
    pos := cellAdd pos h.vector
  let start := pos
  let heading := h
  let d := data.base.drift
  if !decide (Diagonal d) then throw "bad drift"
  let mut front : Std.HashMap Cell Cell := {}
  for i in [:104] do
    let k := channelKey d pos
    let old := front[k]?.getD pos
    if d.1 * pos.1 >= d.1 * old.1 then front := front.insert k pos
    let c := black.contains pos
    if c != standard (data.base.phase + i) then throw "bad base word"
    black := if c then black.erase pos else black.insert pos
    h := h.turn c
    pos := cellAdd pos h.vector
  if pos != cellAdd start d || h != heading then throw "bad base block"
  if front.size != 22 then throw "head count"
  for (p, _) in data.heads do
    let k := channelKey d p
    if front[k]? != some p || first.contains p || initial.contains p then throw "head mismatch"
    front := front.erase k
  if !front.isEmpty then throw "missing head"
  return count

private def auditData : Except String (Nat × Nat × Nat) := do
  let entries := CaiData.entries
  if entries.length != 286 || !bases.all (fun b => entries.any (fun e => e.1 == b)) then
    throw "base set mismatch"
  let mut rows := 0
  let mut total := 0
  let mut heads := 0
  for (ps, data) in entries do
    let n ← auditBase ps data
    rows := rows + data.early.size
    total := total + n
    heads := heads + data.heads.length
  if (rows, total, heads) != (3251455, 577170, 6292) then throw "total mismatch"
  return (rows, total, heads)

#eval show IO Unit from do
  match auditData with
  | .error reason => throw (IO.userError reason)
  | .ok counts => IO.println s!"PASS {counts}"
