import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Specialization
open Module LinearMap
noncomputable section

open Polynomial
variable {I K L : Type} [Fintype K] [Field K] [Field L]

/-- The value at infinity of a homogenized polynomial of prescribed degree r. -/
def projectiveValue (p : L[X]) (r : ℕ) : Option L → L
  | none => p.coeff r
  | some x => p.eval x

theorem affine (ι : K →+* L) (p : L[X]) (hp : p ≠ 0)
    (deg : p.natDegree < Fintype.card K) : ∃ x, p.eval (ι x) ≠ 0 := by
  by_contra! h
  exact hp (p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero ι.injective h deg)

theorem homogeneous (ι : K →+* L) (p : L[X]) (hp : p ≠ 0) (r : ℕ)
    (deg : p.natDegree ≤ r) (hr : r ≤ Fintype.card K) :
    ∃ x : Option K, projectiveValue p r (x.map ι) ≠ 0 := by
  rcases deg.eq_or_lt with h|h
  · subst r
    exact ⟨none,leadingCoeff_ne_zero.mpr hp⟩
  obtain ⟨x,hx⟩ := affine ι p hp (h.trans_le hr)
  exact ⟨some x,hx⟩

variable [DecidableEq I]
/-- A nonzero maximal minor on each good fibre suffices. It need not be
the same minor at different points. -/
theorem grid (ι : K →+* L) (good : (I → Option L) → Prop)
    (slice : ∀ z, good z → ∀ i, ∃ p : L[X], ∃ r : ℕ,
      p ≠ 0 ∧ p.natDegree ≤ r ∧ r ≤ Fintype.card K ∧
      ∀ x, projectiveValue p r x ≠ 0 → good (Function.update z i x))
    (z : I → Option L) (hz : good z) (S : Finset I) :
    ∃ y, good y ∧ ∀ i ∈ S, ∃ x : Option K, y i = x.map ι := by
  induction S using Finset.induction_on with
  | empty => exact ⟨z,hz,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨y,hy,h⟩ := ih
    obtain ⟨p,r,hp,hd,hr,ok⟩ := slice y hy i
    obtain ⟨x,hx⟩ := homogeneous ι p hp r hd hr
    refine ⟨_,ok _ hx,fun j hj => ?_⟩
    by_cases e : j = i
    · exact ⟨x,by rw [e,Function.update_self]⟩
    rw [Function.update_of_ne e]
    exact h j ((Finset.mem_insert.mp hj).resolve_left e)

theorem four (ι : K →+* L) (card : Fintype.card K = 4) (p : L[X]) (hp : p ≠ 0)
    (r : ℕ) (hr : r ≤ 4) (hd : p.natDegree ≤ r) :
    (∃ x : Option K, projectiveValue p r (x.map ι) ≠ 0) ∧
    (r ≤ 3 → ∃ x, p.eval (ι x) ≠ 0) :=
  ⟨homogeneous ι p hp r hd (hr.trans card.ge), fun _ => affine ι p hp (by omega)⟩

end
end SelmerDescent.Specialization
