import AlgebraicLifting.StapledonAll.Counts

/-! Dividing the box contribution by the central power of X. Both
symmetries follow by telescoping differences of reversed rows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

variable {d s l : ℕ} {h a t b : ℝ[X]}

def Backward (d : ℕ) (h a : ℝ[X]) :=
  ∀ i ≤ d+1, ((X-1)*a+h).coeff i = h.coeff (d+1-i)

namespace Backward

theorem balance (H : Backward d h a) {i : ℕ} (hi : i ≤ d) :
    a.coeff i - a.coeff (i+1) + h.coeff (i+1) = h.coeff (d-i) := by
  have e := H (i+1) (by omega)
  rwa [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul,Nat.add_sub_add_right] at e

theorem origin (H : Backward d h a) (hg : h.natDegree ≤ d) (h₀ : h.coeff 0 = 1) :
    a.coeff 0 = 1 := by
  have e := H 0 (Nat.zero_le _)
  rw [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul_zero,h₀,Nat.sub_zero,
    coeff_eq_zero_of_natDegree_lt (hg.trans_lt (Nat.lt_succ_self _))] at e
  linarith

theorem symmetry (H : Backward d h a) (hg : h.natDegree ≤ d) (ha : a.natDegree ≤ d)
    (h₀ : h.coeff 0 = 1) : Palindrome a d := by
  refine ⟨ha,?_⟩
  intro i hi
  induction i with
  | zero =>
    have e := H.balance (le_refl d)
    rw [Nat.sub_self,h₀,coeff_eq_zero_of_natDegree_lt
      (ha.trans_lt (Nat.lt_succ_self _)),coeff_eq_zero_of_natDegree_lt
      (hg.trans_lt (Nat.lt_succ_self _))] at e
    rw [H.origin hg h₀,Nat.sub_zero]
    linarith
  | succ i ih =>
    have e := H.balance (show d-(i+1) ≤ d from Nat.sub_le _ _)
    rw [show d-(i+1)+1 = d-i by omega,show d-(d-(i+1)) = i+1 by omega] at e
    linarith [ih (by omega),H.balance (show i ≤ d by omega)]

theorem complement (H : Backward d h a) (_hl : s + l = d+1)
    (he : uniform l * h = a + t) :
    ∀ i ≤ d+1, ((X-1)*t).coeff i = (X^l*h).coeff i - h.coeff (d+1-i) := by
  intro i hi
  have hh : (X-1) * uniform l = X^l-1 := by
    unfold uniform
    exact mul_geom_sum X _
  have ht : (X-1)*t = X^l*h-((X-1)*a+h) := by
    rw [show t = uniform l * h - a by rw [he,add_sub_cancel_left],mul_sub,←mul_assoc,hh]
    ring
  rw [ht,coeff_sub,H i hi]

theorem zero_window (H : Backward d h a) (hg : h.natDegree ≤ s)
    (hl : s+l = d+1) (he : uniform l*h = a+t) {i : ℕ} (hi : i < l) :
    t.coeff i = 0 := by
  have e := H.complement hl he i (by omega)
  rw [coeff_X_pow_mul',ite_eq_right (by omega),
    coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by omega)),sub_self,
    sub_mul,one_mul,coeff_sub,sub_eq_zero] at e
  induction i with
  | zero => rw [← e,coeff_X_mul_zero]
  | succ i ih =>
    rw [coeff_X_mul] at e
    rw [←e]
    apply ih (by omega)
    have f := H.complement hl he i (by omega)
    rw [coeff_X_pow_mul',ite_eq_right (by omega),
      coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by omega)),sub_self,
      sub_mul,one_mul,coeff_sub,sub_eq_zero] at f
    exact f

end Backward

theorem zero_factor (ht : ∀ i < l, t.coeff i = 0) : ∃ b, t = X^l*b := by
  induction l generalizing t with
  | zero => exact ⟨t,by simp⟩
  | succ l ih =>
    obtain ⟨b,hb⟩ := ih (t := t.divX) (fun i hi => by
      rw [coeff_divX]; exact ht _ (by omega))
    refine ⟨b,?_⟩
    have h := X_mul_divX_add t
    rw [ht 0 (by omega),map_zero,add_zero,hb,←mul_assoc,←pow_succ'] at h
    exact h.symm

theorem uniform_bound (hg : h.natDegree ≤ s) (hl : s+l = d+1) (hp : 0 < l) :
    (uniform l*h).natDegree ≤ d := by
  have hu : (uniform l).natDegree ≤ l-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    have := mem_range.mp hi
    omega
  exact natDegree_mul_le.trans (by omega)

theorem second_part (H : Backward d h a) (hg : h.natDegree ≤ s)
    (ha : a.natDegree ≤ d) (hl : s+l = d+1) (hp : 0 < l) (he : uniform l*h = a+X^l*b) :
    Palindrome b (s-1) ∧ (s = 0 → b = 0) ∧
      ∀ i ≤ s, ((X-1)*b).coeff i = h.coeff i - h.coeff (s-i) := by
  have hb (i : ℕ) (hi : s ≤ i) : b.coeff i = 0 := by
    have h₁ := coeff_eq_zero_of_natDegree_lt
      ((uniform_bound hg hl hp).trans_lt (show d < i+l by omega))
    rw [he,coeff_add,coeff_eq_zero_of_natDegree_lt (ha.trans_lt (by omega)),
      zero_add,coeff_X_pow_mul] at h₁
    exact h₁
  have hf (i : ℕ) (hi : i ≤ s) : ((X-1)*b).coeff i = h.coeff i - h.coeff (s-i) := by
    have e := H.complement hl he (i+l) (by omega)
    rw [←hl,Nat.add_sub_add_right,mul_left_comm,coeff_X_pow_mul,coeff_X_pow_mul] at e
    exact e
  refine ⟨⟨natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => hb _ (by omega)),?_⟩,
    fun hs => ?_,hf⟩
  · intro i hi
    by_cases hs : s = 0
    · simp [hb,hs]
    induction i with
    | zero =>
      have h₁ := hf 0 (Nat.zero_le _)
      have h₂ := hf s le_rfl
      rw [sub_mul,one_mul,coeff_sub,coeff_X_mul_zero,Nat.sub_zero] at h₁
      rw [sub_mul,one_mul,coeff_sub,hb s le_rfl,Nat.sub_self] at h₂
      have e : (X*b).coeff s = b.coeff (s-1) := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ s by omega)] using coeff_X_mul b (s-1)
      rw [Nat.sub_zero]; linarith
    | succ i ih =>
      have h₁ := hf (i+1) (by omega)
      have h₂ := hf (s-1-(i+1)+1) (by omega)
      rw [sub_mul,one_mul,coeff_sub,coeff_X_mul] at h₁ h₂
      rw [show s-1-(i+1)+1 = s-1-i by omega,show s-(s-1-i) = i+1 by omega] at h₂
      rw [show s-(i+1) = s-1-i by omega] at h₁
      linarith only [h₁,h₂,ih (by omega)]
  ext i
  rw [hb i (by omega),Polynomial.coeff_zero]

end AlgebraicLifting.StapledonAll
