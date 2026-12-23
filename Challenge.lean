/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Daniel Litt's Problem #1 (Lam–Litt Conjecture): Eisenstein's Bounded-Denominator Theorem (`Challenge.lean`)

*References:*
- [Daniel Litt's Problem 1](https://www.problemsilike.com/1)
- [Y. H. J. Lam and D. Litt, Algebraicity and integrality of solutions to differential equations, arXiv:2501.13175 (2025)](https://arxiv.org/abs/2501.13175)
- [G. Eisenstein, Über eine allgemeine Eigenschaft der Reihen-Entwicklungen aller algebraischen Funktionen, *Bericht der Königl. Preuss. Akademie der Wissenschaften zu Berlin* (1852), 441–443]

Inlines `LamLitt.ℤAdjoinInvNat` and `LamLitt.IsCoeffIntegralAdjointInvNat` and states
`LamLitt.lam_litt.variants.eisenstein` verbatim from
`FormalConjectures/LittProblems/1.lean` (`google-deepmind/formal-conjectures`
commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`) over stock Mathlib `v4.36.0`,
using the canonical stock-Mathlib `PowerSeries.algebraPolynomial` instance for
`Algebra (Polynomial ℚ) (PowerSeries ℚ)`.
-/

@[expose] public section

open PowerSeries

namespace LamLitt

def ℤAdjoinInvNat (N : ℕ) : Subalgebra ℤ ℚ := Algebra.adjoin ℤ {(1 / N : ℚ)}

/--
There exists $N$ such that for all $n$, the $n$-th coefficient of $f$ is in $\mathbb{Z}[1/N]$.
-/
def IsCoeffIntegralAdjointInvNat (f : PowerSeries ℚ) (N : ℕ) : Prop :=
  ∀ n : ℕ, coeff n f ∈ ℤAdjoinInvNat N

/--
Eisenstein's theorem (1852): an algebraic power series over $\mathbb{Q}[z]$ has bounded
denominators, i.e., there exists $N$ such that all coefficients lie in $\mathbb{Z}[1/N]$.
-/
theorem lam_litt.variants.eisenstein (f : PowerSeries ℚ) (hAlg : IsAlgebraic (Polynomial ℚ) f) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  sorry

end LamLitt
