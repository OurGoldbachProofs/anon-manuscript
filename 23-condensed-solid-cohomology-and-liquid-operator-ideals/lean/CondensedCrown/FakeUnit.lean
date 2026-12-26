import CondensedCrown.FakeClip

noncomputable section
open Finset Module Submodule
open scoped RealInnerProductSpace Classical
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
namespace CondensedCrown.Clips

variable {n : ℕ}
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def vec (x : Fin n → ℝ) : V n := WithLp.toLp 2 x

lemma eval {T : Type} [Fintype T] (x y : T → Fin n → ℝ)
    (h : ∀ i j, eye i j = ∑ k, y k i * x k j) (v : V n) :
    ∑ k, ⟪vec (x k),v⟫ * ⟪v,vec (y k)⟫ = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply,conj_trivial,vec]
  calc
    _ = ∑ i, ∑ j, (∑ k, y k i * x k j) * (v i * v j) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by simp [← h,eye,ite_mul]

def Cancel (n : ℕ) (u : ℝ) :=
  ∃ (T : Type) (_ : Fintype T) (x y : T → Fin n → ℝ),
    (∀ i j, ∑ k, y k i * x k j = 0) ∧
    (∑ k, Real.sqrt (‖x k‖ * ∑ i, |y k i|))^2 ≤ u ∧
    ∀ Q R : Submodule ℝ (V n), (finrank ℝ (Q ⊓ R : Submodule ℝ (V n)):ℝ) ≤
      ∑ k, min 1 (value (vec ∘ x) (vec ∘ y) Q R k)

theorem double {u : ℝ} (hu : HalfCost (eye (ι := Fin n)) u) : Cancel n (4*u) := by
  obtain ⟨T,ft,x,y,h,hc⟩ := hu
  refine ⟨T ⊕ T,inferInstance,Sum.elim x x,Sum.elim y (-y),?_,?_,?_⟩
  · intro i j
    simp [Fintype.sum_sum_type,neg_mul]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,abs_neg]
    linarith only [hc]
  intro Q R
  rw [Fintype.sum_sum_type]
  exact (joint (vec ∘ x) (vec ∘ y) Q R (eval x y h)).trans
    (le_add_of_le_of_nonneg le_rfl (sum_nonneg fun _ _ =>
      le_min zero_le_one (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

theorem unit {a : ℝ} (ha : 28874/18375 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → Cancel n (K * (n:ℝ)^a) := by
  have he : CondensedDeep.Tensor.expn < 2-(2-a) := by
    rw [sub_sub_cancel]
    exact Crown.finite_bound.trans_lt ha
  obtain ⟨C,hc,h⟩ := CondensedDeep.Tensor.tensor _ he
  refine ⟨4*C,by positivity,fun m hm => ?_⟩
  obtain ⟨D,ft,de,u,hd,_,hu,hb⟩ := h m hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin m) ≤ Fintype.card D
    by simpa only [Fintype.card_fin] using hd)
  rw [mul_assoc]
  rw [sub_sub_cancel] at hb
  exact double ((Joint.compress_eye hu e).mono hb)

theorem unit_below :
    (157138:ℝ)/100000 < 11/7 ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → Cancel n (K * (n:ℝ)^((157138:ℝ)/100000)) :=
  ⟨by norm_num,unit (by norm_num)⟩

end CondensedCrown.Clips
