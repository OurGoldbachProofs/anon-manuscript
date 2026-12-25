import AffineShiftedStrip.SeriesPlaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Places
open Singular PowerSeries
open scoped Classical
variable {K : Type*} [Field K]

variable (s : Finset (Place K))
    {h c : Polynomial K} {r : ℕ}

def Covers (h c : Polynomial K) (r : ℕ) :=
  ∀ P, deg P ≤ max 1 (max c.natDegree (h.natDegree+r)) → P ∈ s

theorem cover_mono {n : ℕ} (hs : Covers s h c r) (hn : n ≤ r) : Covers s h c n :=
  fun P hp => hs P (by omega)

variable [Fintype K]
def sumLayer (h c : Polynomial K) (n : ℕ) : ℝ :=
  let : Fintype (Monics K n) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  ∑ u : Monics K n, limitS norm (divides c) (divides (h*u.1))

def F (h c : Polynomial K) : ℝ⟦X⟧ := PowerSeries.mk (sumLayer h c)

theorem canonical_cover (h c : Polynomial K) (r : ℕ) :
    Covers (table K (max 1 (max c.natDegree (h.natDegree+r)))) h c r :=
  fun P hd => (mem_table P _).mpr hd

/-- One coefficient of the infinite product needs only a finite correction table. -/
theorem table_coeff (hh : h ≠ 0) (hc : c ≠ 0) (hs : Covers s h c r) :
    coeff r (F h c) = tail norm s *
      coeff r (masses (Fintype.card K) (normOn s) (degOn s) (divOn s h) (divOn s c)) := by
  let : Fintype (Monics K r) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  let p : s → Polynomial K := fun i => i.1.1
  have he := polynomial_masses p (Subtype.val_injective.comp Subtype.val_injective)
    (fun i => i.1.2.1) (fun i => i.1.2.2) (divOn s h) (divOn s c) r
  rw [F,coeff_mk]
  change _ = tail norm s * coeff r (masses (Fintype.card K)
    (fun i => (Fintype.card K:ℝ)^(p i).natDegree)
    (fun i => (p i).natDegree) (divOn s h) (divOn s c))
  rw [← he,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hout (P : Place K) (hn : P ∉ s) : norm P ≠ 2 ∧ ¬divides c P ∧ ¬divides (h*u.1) P := by
    have hlt : max 1 (max c.natDegree (h.natDegree+r)) < deg P :=
      lt_of_not_ge fun e => hn (hs P e)
    constructor
    · intro e
      have ht := (two_degree P e).2
      omega
    constructor
    · intro e
      have hle : deg P ≤ c.natDegree := Polynomial.natDegree_le_of_dvd e hc
      omega
    · intro e
      have hle : deg P ≤ (h*u.1).natDegree :=
        Polynomial.natDegree_le_of_dvd e (mul_ne_zero hh u.2.1.ne_zero)
      rw [Polynomial.natDegree_mul hh u.2.1.ne_zero,u.2.2] at hle
      omega
  have ei : (fun i : s => divides (h*u.1) i.1) =
      (fun i => divOn s h i ∨ p i ∣ u.1) := by
    funext i
    exact propext i.1.2.2.prime.dvd_mul
  have he' := (infinite_table norm norm_ge (convergence K).1 s _ _ hout).tprod_eq
  rw [ei] at he'
  exact he'

theorem shifted_F (hh : h ≠ 0) (hc : c ≠ 0) (hs : Covers s h c r) (hcop : IsCoprime h c) :
    coeff r (F h c) =
      coeff r (C (globalB s h) *
        (∏ i : s, adjusted (normOn s i) (degOn s i) (divOn s h i) (divOn s c i)) *
        (1-C (Fintype.card K:ℝ)*X)⁻¹) := by
  rw [table_coeff s hh hc hs,slope_series _ (normOn s) (fun i => norm_ge i.1) _ (divOn s h) (divOn s c)
    (fun i hi ci => i.1.2.2.not_isUnit (hcop.isRelPrime hi ci)),globalB,map_mul C (tail norm s)]
  rw [← coeff_C_mul]
  congr 1
  ring

theorem unshifted_F (hh : h ≠ 0) (hs : Covers s h 1 r) :
    coeff r (F h 1) =
      coeff r (C (globalB s h) * X^(missing (normOn s) (divOn s h)) *
        extra (normOn s) (degOn s) (divOn s h) *
          (1-C (Fintype.card K:ℝ)*X)⁻¹) := by
  have he : divOn s (1:Polynomial K) = (fun _ => False) :=
    funext fun i => propext (iff_false_intro
      (fun hd => i.1.2.2.not_isUnit (isUnit_iff_dvd_one.mpr hd)))
  rw [table_coeff s hh one_ne_zero hs,he,F_series _ (normOn s) (fun i => norm_ge i.1)
    (degOn s) (fun i e => (two_degree i.1 e).2),globalB,map_mul C (tail norm s)]
  rw [← coeff_C_mul]
  congr 1
  ring

theorem kappa_table (hh : h ≠ 0) (hs : Covers s h 1 r) :
    kappa (Fintype.card K) (F h 1) r = tail norm s *
      kappa (Fintype.card K) (masses (Fintype.card K) (normOn s) (degOn s) (divOn s h)
        (fun _ => False)) r := by
  have he : divOn s (1:Polynomial K) = (fun _ => False) :=
    funext fun i => propext (iff_false_intro
      (fun hd => i.1.2.2.not_isUnit (isUnit_iff_dvd_one.mpr hd)))
  unfold kappa
  rw [table_coeff s hh one_ne_zero hs,sum_congr rfl (fun i hi =>
    table_coeff s hh one_ne_zero (cover_mono s hs (mem_range.mp hi).le)),he,← mul_sum]
  ring

theorem kappa_first (hh : h ≠ 0) :
    kappa (Fintype.card K) (F h 1) 0 = ordinaryInf h := by
  let t := table K (max 1 (max (1:Polynomial K).natDegree (h.natDegree+0)))
  rw [kappa_table t hh (canonical_cover h 1 _),first_kappa _ (normOn t) (fun i => norm_ge i.1)
    (degOn t) (fun i => deg_pos i.1), criterion t hh (fun P hp => (mem_table P _).mpr (by omega))]
  unfold globalB
  split <;> simp

theorem kappa_range (hh : h ≠ 0) (hs : Covers s h 1 r) :
    (r < missing (normOn s) (divOn s h) → kappa (Fintype.card K) (F h 1) r = 0) ∧
    (missing (normOn s) (divOn s h) ≤ r → globalB s h ≤ kappa (Fintype.card K) (F h 1) r) ∧
    |kappa (Fintype.card K) (F h 1) r| ≤ globalB s h * Real.exp 13 * (r+1) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hj (i : s) : 1 ≤ degOn s i := deg_pos i.1
  have ht (i : s) (e : normOn s i = 2) : degOn s i = 1 := (two_degree i.1 e).2
  have ht0 := (tail_bounds s).1.le
  rw [kappa_table s hh hs]
  refine ⟨fun hr => ?_,fun hr => ?_,?_⟩
  · rw [vanishes _ (normOn s) (fun i => norm_ge i.1) _ ht _ _ hr,mul_zero]
  · exact mul_le_mul_of_nonneg_left (kappa_positive hq hj ht _ _ hr) ht0
  · rw [globalB,abs_mul,abs_of_nonneg ht0,mul_assoc (tail norm s * _),mul_assoc (tail norm s)]
    exact mul_le_mul_of_nonneg_left
      ((kappa_linear hq hj ht (degree_count s) (divOn s h) r).trans_eq (mul_assoc _ _ _)) ht0

end Places
end AffineShiftedStrip
