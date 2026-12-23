# Public Exposition & Specification Audit — Daniel Litt's Problem #1 (Lam–Litt Conjecture): Eisenstein's Theorem

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e59248cf36535a88c7294aab38b7e07d6efa4d07` (`FormalConjectures/LittProblems/1.lean`)

---

## 1. Mathematical Context & Proof Architecture

### 1.1 The Lam–Litt Conjecture and Eisenstein's 1852 Theorem

Daniel Litt's [Problem #1](https://www.problemsilike.com/1) and its generalization by Lam and Litt ([`arXiv:2501.13175`](https://arxiv.org/abs/2501.13175)) study formal power series $f(z) = \sum_{n=0}^\infty a_n z^n \in \mathbb{Q}⟦z⟧$ solving a rational ordinary differential equation
$$f^{(r)}(z) = g\bigl(z, f(z), f'(z), \dots, f^{(r-1)}(z)\bigr), \qquad g = \frac{p}{q} \in \mathbb{Q}(z, y_0, \dots, y_{r-1}),$$
under the regularity hypothesis $q(0, f(0), \dots, f^{(r-1)}(0)) \ne 0$. Lam and Litt conjecture that for any such ODE solution, three conditions are equivalent:
1. $f(z)$ is **algebraic** over $\mathbb{Q}[z]$ (`IsAlgebraic (Polynomial ℚ) f`);
2. There exists a positive integer $N$ such that $a_n \in \mathbb{Z}[1/N]$ for all $n \ge 0$ (`IsCoeffIntegralAdjointInvNat f N`);
3. There exists $\omega : \text{Primes} \to \mathbb{Z}$ with $\lim_{p \to \infty} \omega(p)/p = \infty$ such that $a_0, \dots, a_{\omega(p)} \in \mathbb{Z}_{(p)}$ for every prime $p$.

The foundational unconditional implication $(1) \Rightarrow (2)$ — which holds for *every* algebraic power series $f \in \mathbb{Q}⟦z⟧$, whether or not an auxiliary ODE presentation is given — is **Eisenstein's bounded-denominator theorem (1852)** (`LamLitt.lam_litt.variants.eisenstein`).

### 1.2 Elementary Hensel–Taylor Proof Across Singular Origins ($m \ge 0$)

Textbook proofs of Eisenstein's theorem often pass through algebraic closures $\overline{\mathbb{Q}}$ or Puiseux expansions when the initial derivative $P_Y(0, f(0))$ vanishes at a singular branch point of the curve $P(z, Y) = 0$. In `EisensteinProofs.lean`, we instead formalize a 100% elementary characteristic-zero Hensel–Taylor truncation argument directly inside `PowerSeries ℚ`:

1. **Minimal-degree characteristic-zero annihilator (`exists_min_annihilator`):**
   Among all nonzero polynomials $p(Y) \in (\mathbb{Q}[X])[Y]$ satisfying `aeval f p = 0`, choose one of minimal $Y$-degree $d$. Because `algebraMap (Polynomial ℚ) (PowerSeries ℚ)` is injective (`algebraMap_poly_injective`), $d \ge 1$. Since $\operatorname{char}(\mathbb{Q}[X]) = 0$ and $\mathbb{Q}[X]$ is an integral domain, the formal $Y$-derivative $p'(Y)$ is nonzero of degree $< d$, so minimality forces `aeval f p.derivative ≠ 0` in $\mathbb{Q}⟦X⟧$.
2. **Rational denominator clearing (`exists_cleared_annihilator`):**
   Multiplying $p$ by the product $D > 0$ of all rational denominators of its doubly-indexed coefficients yields $Q \in (\mathbb{Q}[X])[Y]$ whose coefficients lie in $\mathbb{Z}[X] \subseteq \mathbb{Q}[X]$ while preserving $\tilde{Q}(f) = 0$ and $\tilde{Q}'(f) \ne 0$, where $\tilde{Q} = Q.\mathrm{map}(\iota) \in (\mathbb{Q}⟦X⟧)[Y]$.
3. **Shifted Hensel recursion at valuation $m \ge 0$ (`eisenstein_bounded_denominators`):**
   Let $m \in \mathbb{N}$ be the least index where $c := [X^m]\tilde{Q}'(f) \ne 0$, and define
   $$N := (c^{-1}).\mathrm{den} \cdot \prod_{j=0}^m (\mathrm{coeff}_j f).\mathrm{den} \in \mathbb{N}_{>0}.$$
   By `mem_zAdjoinInv_of_den_dvd`, both $c^{-1}$ and $\mathrm{coeff}_0 f, \dots, \mathrm{coeff}_m f$ belong to $\mathbb{Z}[1/N] = \mathrm{Algebra.adjoin}\ \mathbb{Z}\ \{1/N\}$.
   For $k = m + 1 + n$ ($n \ge 0$), assume by strong induction that $\mathrm{coeff}_j f \in \mathbb{Z}[1/N]$ for all $j < L := m + 1 + n$, and decompose $f = A_n + X^L r_n$ where $A_n = \sum_{j < L} (\mathrm{coeff}_j f) X^j$ has all coefficients in $\mathbb{Z}[1/N]$ and $\mathrm{coeff}_0 r_n = \mathrm{coeff}_k f$.
   Applying `Polynomial.exists_mul_sq_add_linear_part_eq_eval_add` to $\tilde{Q}$ at $(A_n, X^L r_n)$ gives $C_2 \in \mathbb{Q}⟦X⟧$ such that
   $$C_2 \cdot X^{2L} r_n^2 + \tilde{Q}'(A_n) \cdot X^L r_n + \tilde{Q}(A_n) = \tilde{Q}(f) = 0.$$
   Extracting the coefficient of $X^{L + m} = X^{2m + 1 + n}$:
   - Since $2L = 2m + 2 + 2n > 2m + 1 + n = L + m$ for all $n \ge 0$, $[X^{L+m}](C_2 X^{2L} r_n^2) = 0$ unconditionally.
   - Since $A_n \equiv f \pmod{X^{m+1}}$ (`eqUpTo_eval`), $[X^i]\tilde{Q}'(A_n) = 0$ for all $i < m$ and $[X^m]\tilde{Q}'(A_n) = c$, collapsing the Cauchy convolution $[X^{L+m}](\tilde{Q}'(A_n) X^L r_n)$ to the single term $c \cdot \mathrm{coeff}_0 r_n = c \cdot \mathrm{coeff}_k f$.
   - Since $\tilde{Q}$ and $A_n$ have all coefficients in $\mathbb{Z}[1/N]$ (`isIntegralSeries_eval`), $b := [X^{L+m}]\tilde{Q}(A_n) \in \mathbb{Z}[1/N]$.
   Hence $\mathrm{coeff}_k f = -c^{-1} b \in \mathbb{Z}[1/N]$, completing the induction.

---

## 2. Specification & Multi-Kernel Parity Audit

1. **Exact Stock-Mathlib Instance & Upstream Signature Parity (`Challenge.lean` & `Solution.lean`):**
   - `Algebra (Polynomial ℚ) (PowerSeries ℚ)` resolves directly to stock Mathlib's `PowerSeries.algebraPolynomial` in `Mathlib.RingTheory.PowerSeries.Basic` (`RingHom.toAlgebra (Polynomial.coeToPowerSeries.algHom ℚ).toRingHom`), identical to `FormalConjectures/LittProblems/1.lean`.
   - `LamLitt.ℤAdjoinInvNat`, `LamLitt.IsCoeffIntegralAdjointInvNat`, and `LamLitt.lam_litt.variants.eisenstein` match `FormalConjectures/LittProblems/1.lean` at `e59248cf36535a88c7294aab38b7e07d6efa4d07` character-for-character and constant-AST-for-constant-AST (`mismatches=0`).
2. **Axiom & Multi-Kernel Replay Hygiene (`Audit.lean` & `leanchecker`):**
   - `Audit.lean` verifies at compile time that `LamLitt.lam_litt.variants.eisenstein` depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`) and enforces byte-for-byte declaration-skeleton parity between `Challenge.lean` and `Solution.lean`, independently replayed via `leanchecker --fresh Solution`.
