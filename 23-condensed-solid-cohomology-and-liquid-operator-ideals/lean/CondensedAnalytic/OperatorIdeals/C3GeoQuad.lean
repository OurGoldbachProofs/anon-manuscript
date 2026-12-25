import CondensedAnalytic.OperatorIdeals.C3GeoSplit

/-! Elementary zero counts for quadratic forms over prime fields.
A single Chevalley–Warning application supplies a first isotropic vector.
On each line transverse to its tangent hyperplane a linear equation remains. -/

noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.C3
namespace Quad
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {B : LinearMap.BilinForm K E}

lemma two_roots [Fintype K] [DecidableEq K] (a b c : K) (ha : a ≠ 0) :
    (univ.filter fun t : K => a*t^2 + b*t + c = 0).card ≤ 2 := by
  by_cases h : ∃ t, a*t^2 + b*t + c = 0
  · obtain ⟨r,hr⟩ := h
    apply le_trans _ (card_le_two (a := r) (b := -b / a - r))
    apply card_le_card
    intro t ht
    have hm : (t-r) * ((t+r)*a+b) = 0 := by
      linear_combination (mem_filter.mp ht).2 - hr
    rcases mul_eq_zero.mp hm with he|he
    · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp he))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr
      ((eq_sub_iff_add_eq).mpr ((eq_div_iff ha).mpr (eq_neg_of_add_eq_zero_left he)))))
  push Not at h
  simp [h]

lemma line_formula (B : LinearMap.BilinForm K E) (v x : E) (t : K) :
    B (x+t • v) (x+t • v) = B v v * t^2 + (B x v + B v x)*t + B x x := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem line_count [Fintype K] [DecidableEq K] [Fintype E]
    {v : E} (hv : B v v ≠ 0) :
    Fintype.card K * (univ.filter (fun x => B x x = 0)).card ≤ Fintype.card E * 2 := by
  have he (t : K) : (∑ x, if B (x + t • v) (x + t • v) = 0 then 1 else 0) =
      (univ.filter (fun x => B x x = 0)).card := by
    rw [card_filter]
    exact Equiv.sum_comp (Equiv.addRight (t • v)) fun x => if B x x = 0 then 1 else 0
  calc
    _ = ∑ _ : K, (univ.filter (fun x => B x x = 0)).card := by simp
    _ = ∑ t : K, ∑ x, if B (x + t • v) (x + t • v) = 0 then 1 else 0 :=
      (sum_congr rfl fun i _ => he i).symm
    _ ≤ ∑ _ : E, 2 := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      simpa only [line_formula,card_filter] using two_roots _ (B x v + B v x) (B x x) hv
    _ = _ := by simp

section
variable [Fintype E]

theorem singleton_zero [DecidableEq K] (h : ¬∃ x : E, x ≠ 0 ∧ B x x = 0) :
    (univ.filter (fun x => B x x = 0)).card = 1 := by
  apply card_eq_one.mpr
  exact ⟨0,eq_singleton_iff_unique_mem.mpr
    ⟨by simp,fun x hx => by_contra fun he => h ⟨x,he,(mem_filter.mp hx).2⟩⟩⟩

open MvPolynomial in
theorem initial_zero [Fintype K] [DecidableEq K] {p : ℕ} [CharP K p] (hp : 1 < p)
    (B : LinearMap.BilinForm K E) (hd : 3 ≤ finrank K E) :
    ∃ x : E, x ≠ 0 ∧ B x x = 0 := by
  let ι := Fin (finrank K E)
  let b := Module.finBasis K E
  let P : MvPolynomial ι K := ∑ i, ∑ j, C (B (b j) (b i)) * X i * X j
  have he : P.totalDegree < Fintype.card ι := by
    apply lt_of_le_of_lt (b := 2) _ (by rw [Fintype.card_fin]; exact hd)
    refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => ?_
    apply (totalDegree_mul _ _).trans
    apply (Nat.add_le_add_right (totalDegree_mul _ _) _).trans
    simp
  have h := char_dvd_card_solutions p he
  have hv (x : ι → K) : MvPolynomial.eval x P = B (b.equivFun.symm x) (b.equivFun.symm x) := by
    simp only [P,map_mul,eval_C,eval_X,Basis.equivFun_symm_apply,map_sum,
      LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hh := Fintype.card_congr (b.equivFun.symm.toEquiv.subtypeEquiv
    (p := fun x => MvPolynomial.eval x P = 0) (q := fun y => B y y = 0)
    (fun x => (hv x).congr_left))
  rw [hh,Fintype.card_subtype] at h
  by_contra hc
  rw [singleton_zero hc,Nat.dvd_one] at h
  exact hp.ne h.symm

end

lemma equation (hs : B.IsSymm) {e f : E} (he : B e e = 0) (hf : B e f = 1)
    (x y : K) (u : plane B e f) :
    B (point B e f (x,y,u)) (point B e f (x,y,u)) =
      (2*y)*x + (B f f*y^2 + B.restrict (plane B e f) u u) := by
  simp only [point,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hs.eq u.val e,hs.eq u.val f,hs.eq f e,left_zero,right_zero,he,hf,
    LinearMap.BilinForm.restrict_apply,LinearMap.domRestrict_apply]
  ring

end Quad

open Quad
theorem few_zeros {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] {B : LinearMap.BilinForm (ZMod p) E} {v : E}
    (hv : B v v ≠ 0) :
    (univ.filter (fun x => B x x = 0)).card ≤ 2 * p^(finrank (ZMod p) E - 1) := by
  have hv' : v ≠ 0 := by intro h; simp [h] at hv
  have hd : 0 < finrank (ZMod p) E := Module.finrank_pos_iff.mpr ⟨v,0,hv'⟩
  have h := line_count hv
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := E),ZMod.card] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.Prime.pos (Fact.out : p.Prime))
  apply h.trans_eq
  rw [mul_left_comm p 2,← pow_succ',Nat.sub_add_cancel hd,mul_comm]

end CondensedAnalytic.OperatorIdeals.C3
