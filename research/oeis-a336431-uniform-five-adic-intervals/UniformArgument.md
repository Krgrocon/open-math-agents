# Removing the octave from an A336431 interval certificate

Take the physical radius between `2^h · 80000` and `2^h · 80250`, where
`h ≥ 7`. Thus the positive input `n` obeys
`5(2^h · 80000)^2 ≤ 2n ≤ 5(2^h · 80250)^2`.
The claim is that two different signed generalized heptagonal indices give
positive practical complements for each such input.

Write `R = 2^(h−7)`. For every signed phase coordinate `x` use the integer
coordinate `X = floor(5x/R)`. This change applies to both roots. Translation
of `x` by `kRB` translates `X` by exactly `5kB`. Reduction modulo `RB` projects
to reduction modulo `5B`. An original closed aperture interval
`[Rda,Rdb]` projects into the closed interval `[5da,5db]`.
Both endpoints follow by monotonicity of floor division.

For opposite-parity root coordinates `x,y` at the initial level there is
an integer `t` satisfying `5(x+y)−3=R·2^26·t`. Reducing this identity
modulo 5 excludes multiples of 5 for `t`. Write `5x=RX+u` and `5y=RY+v`
with `0≤u,v<R`. Then

    R(X+Y−2^26 t) = 3−u−v.

The right side is strictly greater than `−2R` and at most `3R`. The
integer difference on the left after division by `R` belongs to
`{−1,0,1,2,3}`. Consequently all initial projected sums can be tested
with a single progression of step `2^26`, skipping the multiples with
`t≡0 mod 5` and allowing all five offsets.

The four physical aperture scales become `640,800,500,625`. These are the
initial scale and the scales at the three subsequent five-adic lifts.
At every lift the two input roots increase independently by one of five
digits times the current period. Their projected coordinates increase by
the same digits times the projected period, as established by the translation
identity. Both possible assignments of an aperture to the two roots are
tested at each step. Dropping the odd congruence on an individual coordinate
enlarges the finite candidate set and therefore preserves the implication from
a true exceptional input to a surviving line.

For the stated interval the computational checkpoints contain 20, 40, 160
and zero distinct segments. The zero count contradicts existence of a pair
of actual root coordinates for an exceptional input. Since the ascertained
property depends only on this finite geometry, the same certificate applies
for unbounded `h`.

## Audit

From the extracted archive, run `python replay.py --arithmetic-only`.
The independent verifier checks each of the four nonzero residues and
each of the five integer shifts. It reconstructs all four checkpoint
lists from the original tables, repeats the calculation with the compact
tables, and compares every segment and endpoint.

`Projection.lean` gives the general integer floor, period and diagonal
inequalities. `UniformCore.lean` connects those inequalities to the original
pairs of roots and finite interval checks. The concrete all-octave theorem
is `Uniform/Theorem.lean`. The archive's `proof-manifest.json` names both
theorems for the reproducible axiom audits.

The fixed-octave proof in `Physical.lean` uses the original odd congruences.
Its checkpoints have 2, 2, 4 and zero segments. The formal conclusions here
cover the specified intervals of the first A336431 conjecture.
