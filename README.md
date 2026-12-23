# Daniel Litt's Problem #1 (Lam–Litt Conjecture): Eisenstein's Bounded-Denominator Theorem (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of Gotthold Eisenstein's (1852) bounded-denominator theorem for algebraic formal power series over $\mathbb{Q}[z]$ — Implication $(1) \Rightarrow (2)$ of the Lam–Litt conjecture ([`arXiv:2501.13175`](https://arxiv.org/abs/2501.13175); [Litt's Problem #1](https://www.problemsilike.com/1)) — aligned character-for-character with [`FormalConjectures/LittProblems/1.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/LittProblems/1.lean) at commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`.

## Verified Public Theorem (`comparator.json`)

- **`LamLitt.lam_litt.variants.eisenstein`** (*Eisenstein 1852; Lam–Litt 2025*):
  For every formal power series `f : PowerSeries ℚ` satisfying `IsAlgebraic (Polynomial ℚ) f` (with respect to the canonical stock-Mathlib `PowerSeries.algebraPolynomial` instance `Algebra (Polynomial ℚ) (PowerSeries ℚ)`), there exists `N : ℕ` such that `IsCoeffIntegralAdjointInvNat f N`, i.e., for all `n : ℕ`, `PowerSeries.coeff n f ∈ Algebra.adjoin ℤ {(1 / N : ℚ)}`.

## Supporting Architecture (`EisensteinProofs.lean`)

- **`EisensteinProofs.mem_zAdjoinInv_of_den_dvd`**: Proves that whenever `N ≠ 0` and `q.den ∣ N`, the rational `q : ℚ` lies in `Algebra.adjoin ℤ {(1 / N : ℚ)}`.
- **`EisensteinProofs.exists_min_annihilator` & `exists_cleared_annihilator`**: Uses `Nat.find` on the `Y`-degree of nonzero annihilating polynomials in `Polynomial (Polynomial ℚ)` together with injectivity of `algebraMap (Polynomial ℚ) (PowerSeries ℚ)` and characteristic-zero differentiation to produce an integer-cleared annihilating polynomial `Q` satisfying `aeval f Q = 0` and `aeval f Q.derivative ≠ 0`.
- **`EisensteinProofs.isIntegralSeries_eval` & `eqUpTo_eval`**: Establishes subring closure of `ℤ[1/N]`-coefficient power series and mod-$X^{m+1}$ congruence stability under polynomial evaluation.
- **`EisensteinProofs.eisenstein_bounded_denominators`**: Lets $m \ge 0$ be the $X$-adic valuation of $\tilde{Q}'(f)$ with leading coefficient $c \in \mathbb{Q}^\times$, sets $N = (c^{-1}).\mathrm{den} \cdot \prod_{j=0}^m (\mathrm{coeff}_j f).\mathrm{den}$, decomposes $f = A_n + X^{m+1+n} r_n$, and applies `Polynomial.exists_mul_sq_add_linear_part_eq_eval_add` at degree $2m + 1 + n$ (where $2(m + 1 + n) > 2m + 1 + n$ eliminates the quadratic remainder even for singular origin points $m > 0$) to prove `coeff k f ∈ ℤAdjoinInvNat N` by strong induction on $k$.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
