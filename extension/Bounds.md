# Exact delay as a function of distance

Fix one of the two collections of base boards. Let J(R) be the maximum
first period-104 turn over all those bases and all choices of a **new** black
square q with max(|x|, |y|) ≤ R. R is a nonnegative integer and bounds only
the added square. The base squares stay fixed, even for R = 0.

All times are move counts from the original start. The [finite](Near.md)
and [distant](Far.md) certificates give the exact first period-104 turn for
each of the following exhaustive cases.

1. If q is read before the cutoff, use the corresponding finite trial.
2. If it is never read, use the base onset. To include this value at the
   earliest possible radius, count initial black squares and early first
   encounters in the box. Also count the distant first encounters in the
   box, using the disjoint rays below. Their combined count first falls
   below (2R+1)² exactly when an unvisited white square is available.
3. On each distant ray the additional cell is q₀ + nd with n ≥ 0. The
   coordinate signs of q₀ agree with d = (±2, ±2), as tested in study.cjs.
   Its radius is r + 2n with r = ‖q₀‖∞, and its onset is u + 2an for
   the certified anchor onset u and a in {52, 104, 156}.

For R ≥ r, this ray contributes at most and attains

```text
u + 2a floor((R − r)/2) = aR + u − a(r + ((R − r) mod 2)).
```

For each slope and parity the checker takes the greatest intercept.
This gives the following table once all the rays and finite entries are
available. Each column of intercepts corresponds to the parity of R.
The maximum must also include the best finite or unvisited case.

| Final size | Valid from | Slope | Even intercept | Odd intercept | Best finite or unvisited |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 168 | 52 | 88,006 | 87,954 | 215,598 |
| 4 | 168 | 104 | 126,348 | 126,452 | 215,598 |
| 11 | 161 | 52 | 67,615 | 67,667 | 161,322 |
| 11 | 161 | 104 | 63,271 | 63,167 | 161,322 |
| 11 | 161 | 156 | 93,341 | 93,497 | 161,322 |

The checker takes a ceiling at each intersection with a smaller slope
or the constant term. Beyond the greatest ceiling and the stated validity
threshold, the line of largest slope dominates on each parity. Before
that threshold the checker evaluates the exact maximum at every integer
radius. Before a ray becomes available it contributes nothing.

## Closed forms

For **four** squares, the successive records (radius, first turn) before
859 are (0, 64,801), (1, 85,114), (2, 89,201), (3, 165,712) and (8, 215,598).
Use the last record with radius at most R. From R = 859 onwards,

```text
J₄(R) = 104R + 126348 + 104(R mod 2).
```

For **eleven** squares, the records before 435 are (0, 46,663), (1, 84,862),
(5, 100,225), (9, 132,955), (14, 139,841), (18, 141,783) and (20, 161,322).
From R = 435 onwards,

```text
J₁₁(R) = 156R + 93341 + 156(R mod 2).
```

Both thresholds are exact. At the preceding even radius the eventual
formula is strictly smaller than the already attained finite record.

## Best uniform affine bounds

The largest slope a is necessary because an infinite ray attains that
growth. For that slope, the least possible intercept is the maximum of
onset minus a times radius. On each ray the difference is nonincreasing,
so it suffices to check the anchor. For each base the never-read case uses
its least feasible radius. The finite cases were all checked.

- Four squares give **104R + 214766**, with equality for base mask 65794
  and q = (−8, 2) at R = 8.
- Eleven squares give **156R + 158202**, with equality for base mask 318834055
  and q = (20, −18) at R = 20.

[results.json](results.json) contains the winning base mask, q₀ and d for
each line. The [mask convention](../certificates/README.md) specifies the coordinate order.
The envelope is calculated by [study.cjs](study.cjs) without reading the
saved results. The comparison is only over the specified families.
