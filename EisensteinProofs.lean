/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Hensel–Taylor Proof of Eisenstein's Theorem (`EisensteinProofs.lean`)

Proves Eisenstein's (1852) bounded-denominator theorem (`LamLitt.lam_litt.variants.eisenstein`):
every formal power series `f : PowerSeries ℚ` algebraic over `Polynomial ℚ` admits `N : ℕ` such
that `PowerSeries.coeff n f ∈ Algebra.adjoin ℤ {(1 / N : ℚ)}` for all `n : ℕ`.

## Proof Outline
1. Pick a nonzero annihilating polynomial `p : Polynomial (Polynomial ℚ)` of minimal `natDegree`
   with `Polynomial.aeval f p = 0`. In characteristic `0`, `p.derivative ≠ 0` and has strictly
   smaller `Y`-degree, so `Polynomial.aeval f p.derivative ≠ 0`.
2. Multiply `p` by the product `D > 0` of all rational coefficient denominators to obtain
   `Q : Polynomial (Polynomial ℚ)` whose doubly-indexed coefficients are integer casts `(z : ℚ)`,
   preserving `aeval f Q = 0` and `aeval f Q.derivative ≠ 0`.
3. Map `Q` along `ι := algebraMap (Polynomial ℚ) (PowerSeries ℚ)` to `tildeQ`, and let `m : ℕ` be
   the least index where `c := coeff m (tildeQ.derivative.eval f) ≠ 0`.
4. Set `N := (c⁻¹).den * ∏ j ∈ Finset.range (m + 1), (coeff j f).den`. Then `c⁻¹` and
   `coeff j f` (`j ≤ m`) lie in `Algebra.adjoin ℤ {(1 / N : ℚ)}`.
5. For `k = m + 1 + n`, split `f = A_n + X ^ (m + 1 + n) * r_n` and apply
   `Polynomial.exists_mul_sq_add_linear_part_eq_eval_add` to `tildeQ` at `(A_n, X ^ (m + 1 + n) * r_n)`.
   Extracting `coeff (2 * m + 1 + n)` kills the quadratic remainder (`2 * m + 1 + n < 2 * (m + 1 + n)`)
   and isolates `c * coeff (m + 1 + n) f + coeff (2 * m + 1 + n) (tildeQ.eval A_n) = 0`, completing
   the strong induction.
-/

namespace EisensteinProofs

noncomputable section

open Classical Polynomial PowerSeries
open scoped BigOperators

private abbrev zAdjoinInv (N : ℕ) : Subalgebra ℤ ℚ :=
  Algebra.adjoin ℤ {(1 / N : ℚ)}

private lemma intCast_mem_zAdjoinInv (N : ℕ) (z : ℤ) : (z : ℚ) ∈ zAdjoinInv N :=
  (zAdjoinInv N).algebraMap_mem z

private lemma natCast_mem_zAdjoinInv (N : ℕ) (k : ℕ) : (k : ℚ) ∈ zAdjoinInv N := by
  exact_mod_cast intCast_mem_zAdjoinInv N (k : ℤ)

private lemma inv_natCast_mem_zAdjoinInv {N d : ℕ} (hN : N ≠ 0) (hdvd : d ∣ N) :
    (1 / (d : ℚ)) ∈ zAdjoinInv N := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [(zAdjoinInv N).zero_mem]
  · rcases hdvd with ⟨k, rfl⟩
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun hk => hN (by simp [hk]))
    have h1 : (1 / ((d * k : ℕ) : ℚ)) ∈ zAdjoinInv (d * k) :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    have h2 : (k : ℚ) * (1 / ((d * k : ℕ) : ℚ)) ∈ zAdjoinInv (d * k) :=
      (zAdjoinInv (d * k)).mul_mem (natCast_mem_zAdjoinInv (d * k) k) h1
    have heq : (k : ℚ) * (1 / ((d * k : ℕ) : ℚ)) = 1 / (d : ℚ) := by
      push_cast
      field_simp
    rwa [heq] at h2

private lemma mem_zAdjoinInv_of_den_dvd {N : ℕ} (hN : N ≠ 0) {q : ℚ} (hdvd : q.den ∣ N) :
    q ∈ zAdjoinInv N := by
  have hq : q = (q.num : ℚ) * (1 / (q.den : ℚ)) := by
    rw [mul_one_div, Rat.num_div_den]
  rw [hq]
  exact (zAdjoinInv N).mul_mem (intCast_mem_zAdjoinInv N q.num)
    (inv_natCast_mem_zAdjoinInv hN hdvd)

private lemma coeff_algebraMap_poly (a : Polynomial ℚ) (i : ℕ) :
    PowerSeries.coeff i (algebraMap (Polynomial ℚ) (PowerSeries ℚ) a) = a.coeff i := by
  rw [PowerSeries.algebraMap_apply']
  simp

private lemma algebraMap_poly_injective :
    Function.Injective (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) := by
  intro a b hab
  ext i
  have hi := congr_arg (PowerSeries.coeff i) hab
  simpa [coeff_algebraMap_poly] using hi

private lemma exists_min_annihilator (f : PowerSeries ℚ)
    (hAlg : IsAlgebraic (Polynomial ℚ) f) :
    ∃ p : Polynomial (Polynomial ℚ),
      p ≠ 0 ∧ Polynomial.aeval f p = 0 ∧ Polynomial.aeval f p.derivative ≠ 0 := by
  have hex : ∃ d : ℕ, ∃ p : Polynomial (Polynomial ℚ),
      p ≠ 0 ∧ Polynomial.aeval f p = 0 ∧ p.natDegree = d := by
    rcases hAlg with ⟨p, hp0, hpe⟩
    exact ⟨p.natDegree, p, hp0, hpe, rfl⟩
  let d := Nat.find hex
  rcases Nat.find_spec hex with ⟨p, hp0, hpe, hdeg⟩
  change p.natDegree = d at hdeg
  have hd0 : d ≠ 0 := by
    intro hd
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hd)
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp0
      rw [hpC, hc, map_zero]
    have hev : algebraMap (Polynomial ℚ) (PowerSeries ℚ) (p.coeff 0) = 0 := by
      have h1 := hpe
      rw [hpC, Polynomial.aeval_C] at h1
      exact h1
    exact hc0 (algebraMap_poly_injective (hev.trans (map_zero _).symm))
  have hp'_ne : p.derivative ≠ 0 := by
    intro hp'
    have hcoeff : p.derivative.coeff (d - 1) = 0 := by simp [hp']
    rw [Polynomial.coeff_derivative] at hcoeff
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)
    have hcast_d : ((d - 1 : ℕ) : Polynomial ℚ) + 1 = ((d : ℕ) : Polynomial ℚ) := by
      rw [← hd1]
      push_cast
      ring
    rw [hd1, hcast_d] at hcoeff
    have hlead : p.coeff d ≠ 0 := by
      rw [← hdeg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hnat : ((d : ℕ) : Polynomial ℚ) ≠ 0 := by
      intro hcast
      have h0 := congr_arg (fun q : Polynomial ℚ => q.coeff 0) hcast
      simp only [Polynomial.coeff_natCast_ite, ↓reduceIte, Polynomial.coeff_zero,
        Nat.cast_eq_zero] at h0
      exact hd0 h0
    rcases mul_eq_zero.mp hcoeff with h1 | h2
    · exact hlead h1
    · exact hnat h2
  have hp'_deg : p.derivative.natDegree < d := by
    rw [← hdeg]
    exact Polynomial.natDegree_derivative_lt (hdeg.symm ▸ hd0)
  have hp'_eval : Polynomial.aeval f p.derivative ≠ 0 := by
    intro hev
    exact Nat.find_min hex hp'_deg ⟨p.derivative, hp'_ne, hev, rfl⟩
  exact ⟨p, hp0, hpe, hp'_eval⟩

private def polyDenProd (a : Polynomial ℚ) : ℕ :=
  ∏ i ∈ Finset.range (a.natDegree + 1), (a.coeff i).den

private lemma polyDenProd_ne_zero (a : Polynomial ℚ) : polyDenProd a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (a.coeff i).den_ne_zero

private lemma den_dvd_polyDenProd (a : Polynomial ℚ) (i : ℕ) :
    (a.coeff i).den ∣ polyDenProd a := by
  by_cases hi : i < a.natDegree + 1
  · exact Finset.dvd_prod_of_mem (fun j => (a.coeff j).den) (Finset.mem_range.mpr hi)
  · have hgt : a.natDegree < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

private def poly2DenProd (p : Polynomial (Polynomial ℚ)) : ℕ :=
  ∏ k ∈ Finset.range (p.natDegree + 1), polyDenProd (p.coeff k)

private lemma poly2DenProd_ne_zero (p : Polynomial (Polynomial ℚ)) : poly2DenProd p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => polyDenProd_ne_zero (p.coeff k)

private lemma den_dvd_poly2DenProd (p : Polynomial (Polynomial ℚ)) (k i : ℕ) :
    ((p.coeff k).coeff i).den ∣ poly2DenProd p := by
  by_cases hk : k < p.natDegree + 1
  · exact dvd_trans (den_dvd_polyDenProd (p.coeff k) i)
      (Finset.dvd_prod_of_mem (fun j => polyDenProd (p.coeff j)) (Finset.mem_range.mpr hk))
  · have hgt : p.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

private lemma rat_mul_nat_eq_intCast {q : ℚ} {D : ℕ} (hdvd : q.den ∣ D) :
    ∃ z : ℤ, (D : ℚ) * q = (z : ℚ) := by
  rcases hdvd with ⟨t, rfl⟩
  refine ⟨(t : ℤ) * q.num, ?_⟩
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hdq : (q.den : ℚ) * q = (q.num : ℚ) := by
    rw [mul_comm]
    exact ((div_eq_iff hden).mp q.num_div_den).symm
  calc
    (((q.den * t : ℕ) : ℚ) * q) = (t : ℚ) * ((q.den : ℚ) * q) := by
      push_cast
      ring
    _ = (t : ℚ) * (q.num : ℚ) := by rw [hdq]
    _ = (((t : ℤ) * q.num : ℤ) : ℚ) := by push_cast; ring

private lemma exists_cleared_annihilator (f : PowerSeries ℚ)
    (hAlg : IsAlgebraic (Polynomial ℚ) f) :
    ∃ Q : Polynomial (Polynomial ℚ),
      (∀ k i : ℕ, ∃ z : ℤ, (Q.coeff k).coeff i = (z : ℚ)) ∧
      Polynomial.aeval f Q = 0 ∧
      Polynomial.aeval f Q.derivative ≠ 0 := by
  rcases exists_min_annihilator f hAlg with ⟨p, _hp0, hpe, hp'⟩
  let D : ℕ := poly2DenProd p
  have hDne : D ≠ 0 := poly2DenProd_ne_zero p
  let cPoly : Polynomial ℚ := Polynomial.C (D : ℚ)
  let Q : Polynomial (Polynomial ℚ) := Polynomial.C cPoly * p
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro k i
    have hcoeff : (Q.coeff k).coeff i = (D : ℚ) * ((p.coeff k).coeff i) := by
      simp [Q, cPoly]
    rw [hcoeff]
    exact rat_mul_nat_eq_intCast (den_dvd_poly2DenProd p k i)
  · simp [Q, map_mul, hpe]
  · rw [show Q.derivative = Polynomial.C cPoly * p.derivative from
        Polynomial.derivative_C_mul cPoly p,
      map_mul, Polynomial.aeval_C]
    have hc_ne : cPoly ≠ 0 := by
      intro hc
      have h0 := congr_arg (fun q : Polynomial ℚ => q.coeff 0) hc
      simp only [cPoly, Polynomial.coeff_C_zero, Polynomial.coeff_zero,
        Nat.cast_eq_zero] at h0
      exact hDne h0
    have halg_ne : algebraMap (Polynomial ℚ) (PowerSeries ℚ) cPoly ≠ 0 := by
      intro h0
      exact hc_ne (algebraMap_poly_injective (h0.trans (map_zero _).symm))
    exact mul_ne_zero halg_ne hp'

private def isIntegralSeries (N : ℕ) (g : PowerSeries ℚ) : Prop :=
  ∀ j : ℕ, PowerSeries.coeff j g ∈ zAdjoinInv N

private lemma isIntegralSeries_zero (N : ℕ) : isIntegralSeries N 0 :=
  fun j => by simp [(zAdjoinInv N).zero_mem]

private lemma isIntegralSeries_one (N : ℕ) : isIntegralSeries N 1 := by
  intro j
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact (zAdjoinInv N).one_mem
  · exact (zAdjoinInv N).zero_mem

private lemma isIntegralSeries_add {N : ℕ} {a b : PowerSeries ℚ}
    (ha : isIntegralSeries N a) (hb : isIntegralSeries N b) :
    isIntegralSeries N (a + b) :=
  fun j => by simpa [map_add] using (zAdjoinInv N).add_mem (ha j) (hb j)

private lemma isIntegralSeries_mul {N : ℕ} {a b : PowerSeries ℚ}
    (ha : isIntegralSeries N a) (hb : isIntegralSeries N b) :
    isIntegralSeries N (a * b) := by
  intro j
  rw [PowerSeries.coeff_mul]
  exact (zAdjoinInv N).sum_mem fun x _ => (zAdjoinInv N).mul_mem (ha x.1) (hb x.2)

private lemma isIntegralSeries_pow {N : ℕ} {a : PowerSeries ℚ}
    (ha : isIntegralSeries N a) : ∀ k : ℕ, isIntegralSeries N (a ^ k)
  | 0 => by simpa using isIntegralSeries_one N
  | k + 1 => by
      rw [pow_succ]
      exact isIntegralSeries_mul (isIntegralSeries_pow ha k) ha

private lemma isIntegralSeries_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries ℚ) (hF : ∀ x ∈ s, isIntegralSeries N (F x)) :
    isIntegralSeries N (∑ x ∈ s, F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegralSeries_zero N
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isIntegralSeries_add (hF a (Finset.mem_insert_self a s))
        (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private lemma isIntegralSeries_eval {N : ℕ} (P : Polynomial (PowerSeries ℚ))
    (hP : ∀ k : ℕ, isIntegralSeries N (P.coeff k))
    {A : PowerSeries ℚ} (hA : isIntegralSeries N A) :
    isIntegralSeries N (P.eval A) := by
  rw [Polynomial.eval_eq_sum_range]
  exact isIntegralSeries_sum _ _ fun k _ =>
    isIntegralSeries_mul (hP k) (isIntegralSeries_pow hA k)

private def eqUpTo (M : ℕ) (a b : PowerSeries ℚ) : Prop :=
  ∀ j < M, PowerSeries.coeff j a = PowerSeries.coeff j b

private lemma eqUpTo_refl (M : ℕ) (a : PowerSeries ℚ) : eqUpTo M a a :=
  fun _ _ => rfl

private lemma eqUpTo_add {M : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℚ}
    (ha : eqUpTo M a₁ a₂) (hb : eqUpTo M b₁ b₂) :
    eqUpTo M (a₁ + b₁) (a₂ + b₂) := by
  intro j hj
  simp [map_add, ha j hj, hb j hj]

private lemma eqUpTo_mul {M : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℚ}
    (ha : eqUpTo M a₁ a₂) (hb : eqUpTo M b₁ b₂) :
    eqUpTo M (a₁ * b₁) (a₂ * b₂) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  rw [ha x.1 (by omega), hb x.2 (by omega)]

private lemma eqUpTo_pow {M : ℕ} {a₁ a₂ : PowerSeries ℚ}
    (ha : eqUpTo M a₁ a₂) : ∀ k : ℕ, eqUpTo M (a₁ ^ k) (a₂ ^ k)
  | 0 => by simpa using eqUpTo_refl M 1
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact eqUpTo_mul (eqUpTo_pow ha k) ha

private lemma eqUpTo_sum {M : ℕ} {ι : Type*} (s : Finset ι)
    (F G : ι → PowerSeries ℚ) (hFG : ∀ x ∈ s, eqUpTo M (F x) (G x)) :
    eqUpTo M (∑ x ∈ s, F x) (∑ x ∈ s, G x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eqUpTo_refl M 0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact eqUpTo_add (hFG a (Finset.mem_insert_self a s))
        (ih fun x hx => hFG x (Finset.mem_insert_of_mem hx))

private lemma eqUpTo_eval {M : ℕ} (P : Polynomial (PowerSeries ℚ))
    {a₁ a₂ : PowerSeries ℚ} (ha : eqUpTo M a₁ a₂) :
    eqUpTo M (P.eval a₁) (P.eval a₂) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact eqUpTo_sum _ _ _ fun k _ =>
    eqUpTo_mul (eqUpTo_refl M (P.coeff k)) (eqUpTo_pow ha k)

private lemma coeff_X_pow_mul_eq_zero_of_lt (g : PowerSeries ℚ) {j L : ℕ} (hjL : j < L) :
    PowerSeries.coeff j ((PowerSeries.X : PowerSeries ℚ) ^ L * g) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr hjL]

private lemma coeff_X_pow_mul_add (g : PowerSeries ℚ) (L m : ℕ) :
    PowerSeries.coeff (L + m) ((PowerSeries.X : PowerSeries ℚ) ^ L * g) =
      PowerSeries.coeff m g := by
  simpa [add_comm] using PowerSeries.coeff_X_pow_mul g L m

/-- **Eisenstein's bounded-denominator theorem (1852)**: every formal power series in
`PowerSeries ℚ` algebraic over `Polynomial ℚ` has all coefficients in `ℤ[1/N]` for a single
positive natural number `N`. -/
public theorem eisenstein_bounded_denominators (f : PowerSeries ℚ)
    (hAlg : IsAlgebraic (Polynomial ℚ) f) :
    ∃ N : ℕ, ∀ n : ℕ, PowerSeries.coeff n f ∈ Algebra.adjoin ℤ {(1 / N : ℚ)} := by
  rcases exists_cleared_annihilator f hAlg with ⟨Q, hQint, hQeval, hQderiv⟩
  let ι : Polynomial ℚ →+* PowerSeries ℚ := algebraMap (Polynomial ℚ) (PowerSeries ℚ)
  let tildeQ : Polynomial (PowerSeries ℚ) := Q.map ι
  have htilde_eval : tildeQ.eval f = 0 := by
    simpa [tildeQ, ι, Polynomial.aeval_def, Polynomial.eval_map] using hQeval
  have htilde_deriv_ne : tildeQ.derivative.eval f ≠ 0 := by
    have hmap : tildeQ.derivative = Q.derivative.map ι := Polynomial.derivative_map Q ι
    rw [hmap]
    simpa [ι, Polynomial.aeval_def, Polynomial.eval_map] using hQderiv
  have hex_m : ∃ j : ℕ, PowerSeries.coeff j (tildeQ.derivative.eval f) ≠ 0 := by
    by_contra hno
    push Not at hno
    apply htilde_deriv_ne
    ext j
    simp [hno j]
  let m : ℕ := Nat.find hex_m
  let c : ℚ := PowerSeries.coeff m (tildeQ.derivative.eval f)
  have hc_ne : c ≠ 0 := Nat.find_spec hex_m
  have hm_lt : ∀ i < m, PowerSeries.coeff i (tildeQ.derivative.eval f) = 0 := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex_m hi hne
  let prefProd : ℕ := ∏ j ∈ Finset.range (m + 1), (PowerSeries.coeff j f).den
  let N : ℕ := (c⁻¹).den * prefProd
  have hpref_ne : prefProd ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (PowerSeries.coeff j f).den_ne_zero
  have hN_ne : N ≠ 0 := mul_ne_zero (c⁻¹).den_ne_zero hpref_ne
  have hcinv_mem : c⁻¹ ∈ zAdjoinInv N :=
    mem_zAdjoinInv_of_den_dvd hN_ne ⟨prefProd, rfl⟩
  have hpref_mem : ∀ j ≤ m, PowerSeries.coeff j f ∈ zAdjoinInv N := by
    intro j hj
    have hdvd_pref : (PowerSeries.coeff j f).den ∣ prefProd :=
      Finset.dvd_prod_of_mem (fun t => (PowerSeries.coeff t f).den)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact mem_zAdjoinInv_of_den_dvd hN_ne (dvd_trans hdvd_pref (dvd_mul_left _ _))
  have htilde_coeff_int : ∀ k : ℕ, isIntegralSeries N (tildeQ.coeff k) := by
    intro k i
    rw [Polynomial.coeff_map, coeff_algebraMap_poly]
    rcases hQint k i with ⟨z, hz⟩
    rw [hz]
    exact intCast_mem_zAdjoinInv N z
  refine ⟨N, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkm : k ≤ m
    · exact hpref_mem k hkm
    · have hkgt : m + 1 ≤ k := by omega
      let n : ℕ := k - (m + 1)
      have hk_eq : k = m + 1 + n := by omega
      let L : ℕ := m + 1 + n
      let A : PowerSeries ℚ := PowerSeries.mk fun j =>
        if j < L then PowerSeries.coeff j f else 0
      let r : PowerSeries ℚ := PowerSeries.mk fun j =>
        PowerSeries.coeff (L + j) f
      have hf_split : f = A + (PowerSeries.X : PowerSeries ℚ) ^ L * r := by
        ext j
        rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
        split_ifs with h1 h2 h2
        · exfalso; omega
        · simp
        · have hj_eq : L + (j - L) = j := Nat.add_sub_of_le h2
          simp [r, PowerSeries.coeff_mk, hj_eq]
        · exfalso; omega
      have hA_int : isIntegralSeries N A := by
        intro j
        rw [PowerSeries.coeff_mk]
        split_ifs with hj
        · exact ih j (by omega)
        · exact (zAdjoinInv N).zero_mem
      have hAf_up : eqUpTo (m + 1) A f := by
        intro j hj
        have hjL : j < L := by omega
        simp [A, PowerSeries.coeff_mk, hjL]
      have hderiv_up : eqUpTo (m + 1) (tildeQ.derivative.eval A) (tildeQ.derivative.eval f) :=
        eqUpTo_eval tildeQ.derivative hAf_up
      rcases Polynomial.exists_mul_sq_add_linear_part_eq_eval_add tildeQ A
          ((PowerSeries.X : PowerSeries ℚ) ^ L * r) with ⟨C₂, hTaylor⟩
      have hTaylor0 :
          C₂ * ((PowerSeries.X : PowerSeries ℚ) ^ L * r) ^ 2 +
            tildeQ.derivative.eval A * ((PowerSeries.X : PowerSeries ℚ) ^ L * r) +
            tildeQ.eval A = 0 := by
        rw [hTaylor, ← hf_split, htilde_eval]
      let idx : ℕ := L + m
      have hquad_zero :
          PowerSeries.coeff idx (C₂ * ((PowerSeries.X : PowerSeries ℚ) ^ L * r) ^ 2) = 0 := by
        have hrew : C₂ * ((PowerSeries.X : PowerSeries ℚ) ^ L * r) ^ 2 =
            (PowerSeries.X : PowerSeries ℚ) ^ (2 * L) * (C₂ * r ^ 2) := by
          ring
        rw [hrew]
        exact coeff_X_pow_mul_eq_zero_of_lt (C₂ * r ^ 2) (by omega)
      have hlin_eq :
          PowerSeries.coeff idx
              (tildeQ.derivative.eval A * ((PowerSeries.X : PowerSeries ℚ) ^ L * r)) =
            c * PowerSeries.coeff k f := by
        have hrew : tildeQ.derivative.eval A * ((PowerSeries.X : PowerSeries ℚ) ^ L * r) =
            (PowerSeries.X : PowerSeries ℚ) ^ L * (tildeQ.derivative.eval A * r) := by
          ring
        rw [hrew]
        change PowerSeries.coeff (L + m)
            ((PowerSeries.X : PowerSeries ℚ) ^ L * (tildeQ.derivative.eval A * r)) =
          c * PowerSeries.coeff k f
        rw [coeff_X_pow_mul_add, PowerSeries.coeff_mul]
        have hsingle :
            ∑ x ∈ Finset.antidiagonal m,
                PowerSeries.coeff x.1 (tildeQ.derivative.eval A) * PowerSeries.coeff x.2 r =
              PowerSeries.coeff m (tildeQ.derivative.eval A) * PowerSeries.coeff 0 r := by
          refine Finset.sum_eq_single (m, 0) ?_ ?_
          · intro x hx hne
            have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
            have hxlt : x.1 < m := by
              rcases x with ⟨x1, x2⟩
              simp only at hsum hne ⊢
              by_contra hge
              have hx1 : x1 = m := by omega
              have hx2 : x2 = 0 := by omega
              exact hne (Prod.ext hx1 hx2)
            have h0 : PowerSeries.coeff x.1 (tildeQ.derivative.eval A) = 0 := by
              rw [hderiv_up x.1 (by omega)]
              exact hm_lt x.1 hxlt
            simp [h0]
          · intro hnotmem
            exfalso
            exact hnotmem (Finset.mem_antidiagonal.mpr (Nat.add_zero m))
        rw [hsingle, hderiv_up m (Nat.lt_succ_self m)]
        have hr0 : PowerSeries.coeff 0 r = PowerSeries.coeff k f := by
          simp [r, PowerSeries.coeff_mk, L, hk_eq]
        rw [hr0]
      have hcoeff_eq := congr_arg (PowerSeries.coeff idx) hTaylor0
      simp only [map_add, map_zero, hquad_zero, hlin_eq, zero_add] at hcoeff_eq
      have hb_mem : PowerSeries.coeff idx (tildeQ.eval A) ∈ zAdjoinInv N :=
        isIntegralSeries_eval tildeQ htilde_coeff_int hA_int idx
      have hsolve : PowerSeries.coeff k f = -(c⁻¹ * PowerSeries.coeff idx (tildeQ.eval A)) := by
        have h1 : c * PowerSeries.coeff k f = -PowerSeries.coeff idx (tildeQ.eval A) :=
          eq_neg_of_add_eq_zero_left hcoeff_eq
        calc
          PowerSeries.coeff k f = c⁻¹ * (c * PowerSeries.coeff k f) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
          _ = c⁻¹ * (-PowerSeries.coeff idx (tildeQ.eval A)) := by rw [h1]
          _ = -(c⁻¹ * PowerSeries.coeff idx (tildeQ.eval A)) := mul_neg _ _
      rw [hsolve]
      exact (zAdjoinInv N).neg_mem ((zAdjoinInv N).mul_mem hcinv_mem hb_mem)

end

end EisensteinProofs
