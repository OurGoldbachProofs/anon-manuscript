module
public import EffectiveRothLehmerAndPisot.DobrowolskiConfluence
public import EffectiveRothLehmerAndPisot.DobrowolskiPrimes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot
noncomputable section
open Polynomial Finset Matrix Real

variable {K : Type*} [Field K] [Algebra ℚ K] {d k : ℕ} {S : Finset ℕ}
variable (a : DobRoots K d) (e : K →ₐ[ℚ] ℂ)

def dobExponent : Fin k ⊕ S → ℕ
  | .inl _ => 1
  | .inr p => p.1

def dobRepeat : Fin k ⊕ S → ℕ
  | .inl _ => k
  | .inr _ => 1

def dobPoint (u : (Fin k ⊕ S) × Fin d) : ℂ := e (a.z u.2 ^ dobExponent u.1)

def dobMass := ∑ i, log (max 1 ‖e (a.z i)‖)

lemma dob_mass_nonneg : 0 ≤ dobMass a e :=
  sum_nonneg fun _ _ => Real.log_nonneg (le_max_left _ _)

lemma dob_mass_sum :
    ∑ u : (Fin k ⊕ S) × Fin d, log (max 1 ‖dobPoint a e u‖) =
      (k + ∑ p : S, (p.1 : ℝ)) * dobMass a e := by
  have h (b : Fin k ⊕ S) (i : Fin d) :
      log (max 1 ‖dobPoint a e (b, i)‖) = dobExponent b * log (max 1 ‖e (a.z i)‖) := by
    unfold dobPoint
    rw [map_pow, norm_pow, ← Real.log_pow, max_pow_of_nonneg zero_le_one (norm_nonneg _), one_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [h, ← mul_sum]
  rw [← sum_mul, Fintype.sum_sum_type]
  simp [dobExponent, dobMass]

lemma dob_repeat_sum (hs : S.card = k^2) :
    (∑ u : (Fin k ⊕ S) × Fin d, (dobRepeat u.1 : ℝ)) = 2 * d * (k : ℝ)^2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [dobRepeat, hs]
  ring

lemma dob_total_pairs :
    ∑ u : (Fin k ⊕ S) × Fin d, ∑ v : (Fin k ⊕ S) × Fin d,
      log ‖dobPoint a e u - dobPoint a e v‖ =
      ∑ b : Fin k ⊕ S, ∑ c : Fin k ⊕ S, dobPair a e (dobExponent b) (dobExponent c) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

variable [FiniteDimensional ℚ K]

lemma dob_fibers (hp : ∀ p ∈ S, Nat.Prime p)
    (hg : ∀ p ∈ S, Function.Injective (fun i => a.z i ^ p))
    (u : (Fin k ⊕ S) × Fin d) :
    (univ.filter fun v : (Fin k ⊕ S) × Fin d => dobPoint a e v = dobPoint a e u).card ≤ dobRepeat u.1 := by
  rcases u with ⟨b, i⟩
  cases b with
  | inl r =>
    refine le_trans (card_le_card (t := (univ : Finset (Fin k)).image
      (fun j => (Sum.inl j, i))) ?_) (card_image_le.trans (by simp [dobRepeat]))
    rintro ⟨b, j⟩ hv
    have he := e.injective (mem_filter.mp hv).2
    cases b with
    | inl t =>
      simp only [dobExponent, pow_one] at he
      exact mem_image.mpr ⟨t, mem_univ _, by rw [a.distinct he]⟩
    | inr q => exact ((hp _ q.property).ne_one (dob_separate a he)).elim
  | inr p =>
    refine le_trans (card_le_card (t := {(Sum.inr p, i)}) ?_) (by simp [dobRepeat])
    rintro ⟨b, j⟩ hv
    have he := e.injective (mem_filter.mp hv).2
    cases b with
    | inl t => exact ((hp _ p.property).ne_one (dob_separate a he).symm).elim
    | inr q =>
      have hqp : q = p := Subtype.ext (dob_separate a he)
      subst q
      exact mem_singleton.mpr (by rw [show j = i from hg _ p.property he])

variable [CharZero K] [IsGalois ℚ K]
lemma dob_total_lower (hs : S.card = k^2) (hk : 1 ≤ k)
    (hp : ∀ p ∈ S, Nat.Prime p) (hpk : ∀ p ∈ S, k ≤ p) :
    (d : ℝ) * k^3 * log k ≤
      ∑ b : Fin k ⊕ S, ∑ c : Fin k ⊕ S, dobPair a e (dobExponent b) (dobExponent c) := by
  have h (p : S) : k * (d * log k) ≤
      ∑ c : Fin k ⊕ S, dobPair a e p.val (dobExponent c) := by
    rw [Fintype.sum_sum_type]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => dob_pair_nonneg a e _ _))
    rw [show (k : ℝ) * (d * log k) = ∑ _ : Fin k, (d : ℝ) * log k by simp]
    refine sum_le_sum (fun _ _ => le_trans ?_ (dob_pair_prime a e (hp _ p.property)))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast hk) (by exact_mod_cast hpk _ p.property)) (Nat.cast_nonneg _)
  rw [Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => dob_pair_nonneg a e _ _))
  refine le_trans ?_ (sum_le_sum (s := univ) (fun p _ => h p))
  rw [sum_const, card_univ, Fintype.card_coe, hs, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem dob_raw [NeZero d] [NeZero k]
    (hs : S.card = k^2) (hp : ∀ p ∈ S, Nat.Prime p) (hpk : ∀ p ∈ S, k ≤ p)
    (hg : ∀ p ∈ S, Function.Injective (fun i => a.z i ^ p)) :
    let N := ((k : ℝ) + k^2) * d
    (d : ℝ) * k^3 * log k ≤ 2 * ((N + 2 * d * k^2) * log N +
      N * ((k + ∑ p : S, (p.1 : ℝ)) * dobMass a e)) := by
  have h := dob_energy (dobPoint (k := k) (S := S) a e)
    (fun u => dobRepeat u.1) (dob_fibers a e hp hg)
  rw [dob_repeat_sum hs, dob_mass_sum, dob_total_pairs, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_fin, hs] at h
  push_cast at h
  exact (dob_total_lower a e hs (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) hp hpk).trans h

#print axioms dob_mass_nonneg
#print axioms dob_mass_sum
#print axioms dob_repeat_sum
#print axioms dob_total_pairs
#print axioms dob_fibers
#print axioms dob_total_lower
#print axioms dob_raw

end
end EffectiveRothLehmerAndPisot
