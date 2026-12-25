import CondensedAnalytic.OperatorIdeals.C4GeomSlice
import CondensedAnalytic.OperatorIdeals.C4AtomError

/-! Correcting the seven-dimensional tangent averages by a family
of partition kernels before repairing the remaining sparse entries. -/
noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
open CondensedAnalytic.OperatorIdeals.C3
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}
    [Fintype E] [DecidableEq E]

def polar (B : LinearMap.BilinForm (ZMod p) E) (i j : E) :=
  ((cone B).card:ℝ)⁻¹ * ∑ y ∈ cone B, mark p (B i y) (B j y)

lemma polar_error (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (i j : E) :
    |(if i = j then 1 else (0:ℝ)) - polar B i j| ≤ 2/(p:ℝ)^3 := by
  have hc : Fintype.card ↥(cone B) = p^6-1 := by
    rw [Fintype.card_coe,card_cone,odd_zeros (m := 3) hp hs hb hd]
  let v := (Fintype.equivFinOfCardEq hc).symm
  have h := Further.local_error hp hs hb hd v i j
  rw [Equiv.sum_comp v (fun y => mark p (B i y.val) (B j y.val)),
    sum_coe_sort (cone B) (fun y => mark p (B i y) (B j y)),
    Fintype.card_fin,← hc,Fintype.card_coe] at h
  exact h

variable {ι : Type} [Fintype ι]

theorem gap (hp : 3 ≤ p) (hn : Fintype.card ι = p^18)
    (hs : B.IsSymm) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9)
    (l : C3.Lines B R) (s : ∀ x : ↥R, Slice B x.val)
    (A : ι → E →ₗ[ZMod p] E) (hA : ∀ i u v, B (A i u) v = -B (A i v) u)
    (S : ℕ → ι → Finset ι)
    (he : ∀ i h, i ≠ h → ∀ j, j ≤ 4 → (j = 4 ∨ i ∉ S (j+1) h) →
      (R.filter fun x => ∃ c : ZMod p, A i x - A h x = c • x).card ≤ 27*p^j) :
    ∃ D : ι → ι → ℝ, C3.HalfCost D (4*(p:ℝ)^29) ∧ (∀ i, (M0 s A+D) i i=1) ∧
      (∀ i h, i ≠ h → ∀ j, j ≤ 4 → (j = 4 ∨ i ∉ S (j+1) h) →
        |(M0 s A+D) i h| ≤ 54*(p:ℝ)^j/(p:ℝ)^7) := by
  have ha (i x) : B (A i x) x = 0 := by
    exact (mul_eq_zero.mp (show 2*B (A i x) x = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (hA i x x))).resolve_left (char_ne_two hp)
  have hpr : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨hk,hk'⟩ := line_bounds l hp (odd_zeros (m := 4) hp hs hb hd)
  let _ : Nonempty ↥R := Fintype.card_pos_iff.mp ((pow_pos (by omega : 0 < p) _).trans_le hk)
  let e (x : ↥R) := Fintype.equivFinOfCardEq (s x).bucket_card
  choose w c hw using fun (x : ↥R) (i : ι) => ((s x).reduce (A i x.val) (ha _ _)).exists
  let f (x : ↥R) (i : ι) := e x (w x i)
  let u (x : ↥R) (z : Fin (p^7)) (j : ι) : ℝ :=
    (if (e x).symm z = w x j then 1 else (0:ℝ)) -
      polar (B.restrict (s x).T) ((e x).symm z) (w x j)
  have hu (x z i) : |u x z i| ≤ 2/(p:ℝ)^3 :=
    polar_error hp (hs.restrict _) (s x).nondeg (s x).rank _ _
  have hf (x : ↥R) (i j : ι) : f x i = f x j ↔
      ∃ t : ZMod p, A i x.val - A j x.val = t • x.val :=
    (e x).injective.eq_iff.trans ((s x).collision (hw x i) (hw x j))
  have hc (i j : ι) : (M0 s A+bucket f u) i j =
      (Fintype.card ↥R:ℝ)⁻¹ * (univ.filter fun x => f x i = f x j).card := by
    have ht : ((univ.filter fun x => f x i = f x j).card : ℝ) =
        ∑ x, if f x i = f x j then 1 else (0:ℝ) := by simp
    rw [Pi.add_apply,Pi.add_apply,M0,bucket,ht,Fintype.card_coe,← mul_add,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have hj (i : ι) (v : (s x).T) : B (A i x.val) v.val = B.restrict (s x).T (w x i) v :=
      (s x).read hs (hw x i) _
    simp only [hj,u,f,polar,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,add_sub_cancel]
  refine ⟨bucket f u,?_,?_,?_⟩
  · apply (bucket_cost f u (by positivity) hu).mono
    rw [Fintype.card_fin,hn]
    push_cast
    have hk'' : (Fintype.card ↥R:ℝ) ≤ 2*(p:ℝ)^7 := by exact_mod_cast hk'
    field_simp
    linarith only [hk'']
  · intro i
    rw [hc]
    have hn₀ : (Fintype.card ↥R:ℝ) ≠ 0 := by positivity
    rw [filter_true_of_mem (fun _ _ => rfl),card_univ,inv_mul_cancel₀ hn₀]
  intro i j hij t ht ht'
  rw [hc,← div_eq_inv_mul,flag_card hf i j]
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  apply div_le_div₀
  · positivity
  · exact_mod_cast (he i j hij t ht ht').trans
      (Nat.mul_le_mul_right _ (by decide : 27 ≤ 54))
  · positivity
  · exact_mod_cast hk

end CondensedAnalytic.OperatorIdeals.Further
