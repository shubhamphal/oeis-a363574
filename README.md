# oeis-a363574

Lean 4 / Mathlib formalization resolving both logarithmic congruence
conjectures of Paul D. Hanna on OEIS sequence
[A363574](https://oeis.org/A363574) (June 10, 2023) and the paired logarithmic
sequence [A363568](https://oeis.org/A363568) (June 11, 2023), together with
modulo-8 bilateral reduction, three-colored partition congruences, Euler
transform laws, and 4-adic deformations.

## Main Results

Let `theta_4(x) = sum_{n in Z} (-1)^n * x^(n^2)` be the fourth Jacobi theta
series, and consider the formal bilateral equation

```text
theta_4(x) = sum_{n in Z} x^n * (2 * A(x) - x^n)^(n - 1)
```

formed in `LaurentSeries Q` with integer-exponent powers and coefficient-wise
formal convergence (`OeisA363574.SatisfiesTheta4Eq`). The module
`OeisA363574.lean` proves:

1. **Unique existence and Hanna's conjectures for A363574 and A363568**
   (`logDeriv_mod_four_formula`, `hanna_a363574_conjectures`,
   `hanna_a363568_conjectures`, `initial_terms_a363574_and_a363568`): there is
   a unique `A in PowerSeries Z` solving the bilateral equation (`a(0..3) = 1,
   2, 11, 70`), and for every `n >= 1` the normalized Mercator logarithmic
   coefficient `L(n) = n * [x^n] log A(x)` is an even integer satisfying
   `L(n) = 2 (mod 4)` if and only if `n = k^2` or `n = 2 * k^2` for some
   `k >= 1` (OEIS A028982), simultaneously settling the equivalent conjectures
   for `L(x)` in OEIS A363568 (`L(1..3) = 2, 18, 152`).
2. **Modulo-8 bilateral collapse, solvability, and Jacobi/Gauss products**
   (`bilateral_mod_eight`, `existsUnique_bilateral_solution_iff`,
   `master_congruences_mod_two_and_four`, `jacobi_cube_product_identity`,
   `gauss_psi_product_identity`, `jacobi_theta4_product_identity`): for every
   `A in 1 + x * Z[[x]]`, the bilateral sum is congruent modulo `8` to
   `-theta_4(x) - 2 * A(x) * J(x^2) + 4 * A(x)^2 * psi(x^8)`; solvability in
   `Z[[x]]` holds iff the target lies in `1 + 2 * x * Z[[x]]`; `A(x) * psi(x^2)
   = 1 (mod 2)` and `A(x) * J(x^2) = R(x) (mod 4)`; and the Jacobi cube, Gauss
   `psi`, and Jacobi `theta_4` product identities hold from first principles.
3. **Universal bilateral vanishing and companion identities**
   (`bilateral_vanishing_identity`, `hanna_companion_identities`):
   `sum_{n in Z} x^n * (B(x) - x^n)^n = 0` for all `B in PowerSeries Q`,
   yielding all five companion bilateral identities stated in OEIS A363574.
4. **Three-colored partitions, Euler transform, and 4-adic deformations**
   (`coeff_mod_four_three_color_partitions`, `euler_product_exponents`,
   `four_adic_deformation_theorem`, `theta3_bilateral_conjectures`): exact
   modulo-4 formulas for `a(2 k)` and `a(2 k + 1)` via `p_3(k)` (OEIS A000716),
   Euler-product congruences `e_k = 2 (mod 4)` and `e_{2 k} = 0 (mod 2)` for
   odd `k >= 1`, and the deformation law `L_B(n) = L(n) + 2 * n * h_n (mod 4)`
   across `theta_4 + 4 * H`, including `theta_3(x)` (`L_3(n) = 2 (mod 4)` iff
   `n in {2 * r^2, 4 * r^2 : r >= 1}`).

All 16 exported theorems are sorry-free and depend only on the standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `OeisA363574.lean` -- definitions and complete proofs.
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement-only
  challenge module, solution wrapper, and comparator configuration.
- `paper/oeis_a363574.tex`, `paper/oeis_a363574.pdf` -- companion AMS paper.
- `formalization.yaml` -- structured metadata and theorem alignment.
- `scripts/`, `test/`, `docbuild/` -- source hygiene, metadata validation, and
  documentation build configuration.

## Building and Verification

Using Lean `v4.35.0-rc2` (`lean-toolchain`) and Mathlib `v4.35.0-rc2`:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (`LICENSE`).
