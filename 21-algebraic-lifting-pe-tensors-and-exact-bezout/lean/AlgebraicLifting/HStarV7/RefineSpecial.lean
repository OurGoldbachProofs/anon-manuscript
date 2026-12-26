import AlgebraicLifting.HStarV7.RefineBox

/-! The injection of marked box points under a stellar subdivision.
An extra corner occurs at each intermediate height. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7
open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Classical

namespace Stellar
variable {β ι : Type} [Fintype β] {F : Frame β ι} {q : Space ι}
  {m : β → Prop} {k : ℕ} {z : β → ℝ}
variable {G : posRays z → Frame β ι}

abbrev Children (G : posRays z → Frame β ι) (m : β → Prop) (q : Space ι) (k : ℕ) :=
  Σ i : posRays z, markedBox (G i) (fun j => m j ∨ j = i.val) q k

def preferredChild (u : β → ℝ) (w : Children G m q k) : Prop :=
  residueOf w.2 = 0 → below (posRays z) (slope z u) (slope z u w.1) =
    preferred (posRays z) (slope z u)

theorem marked_image (hz : ∀ j, 0 ≤ z j) (hm : ∃ i, m i ∧ 0 < z i)
    (hc : ∀ i, replaceAt F (G i) z i.val) (ht : ∀ i j, (G i).coord q j ≠ 0)
    (y : markedBox F m q k) :
    ∃ w : Children G m q k, residueOf w.2 = residueOf y ∧ preferredChild (F.coord q) w := by
  have hi := slope_inj (g := fun i => (G i).coord q) (fun i => hc i q) ht
  let E := active z (coordsOf y)
  have he : E.Nonempty := by
    obtain ⟨j,hj,hp⟩ := hm
    exact ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,marked_zero y j hj⟩⟩
  obtain ⟨j,hj,hr,hs⟩ := preferred_score (E := E)
    (hi.mono (show (E : Set β) ⊆ ↑(posRays z) from fun _ h => active_sub _ _ h)) he
  let i : posRays z := ⟨j,active_sub _ _ hj⟩
  obtain ⟨w,hw⟩ := transport y (hc i) (ht i) hz hj hs
  refine ⟨⟨i,w⟩,hw,fun hz' => ?_⟩
  have hy : residueOf y = 0 := hw.symm.trans hz'
  have he' : E = posRays z := by
    apply filter_true_of_mem
    exact fun j _ => congrFun hy j
  rw [he'] at hr
  exact hr

theorem additional_corner (hz : ∀ j, 0 ≤ z j)
    (hc : ∀ i, replaceAt F (G i) z i.val) (ht : ∀ i j, (G i).coord q j ≠ 0)
    (hk : outside z (F.coord q) < k ∧ k < outside z (F.coord q) + (posRays z).card) :
    ∃ w : Children G m q k, ¬preferredChild (F.coord q) w := by
  have hi := slope_inj (g := fun i => (G i).coord q) (fun i => hc i q) ht
  obtain ⟨j,hj,hr,hs⟩ := extra_score hi (n := k - outside z (F.coord q)) (by omega) (by omega)
  let i : posRays z := ⟨j,hj⟩
  have he : (∑ l, digit ((G i).coord q l)) = k := by
    rw [total_sum (hc i q) i.property hz]
    change outside z (F.coord q) + score (posRays z) (slope z (F.coord q)) j = k
    omega
  obtain ⟨w,hw⟩ := marked_corner (G i) (fun l => m l ∨ l = i.val) q (ht i) he
  exact ⟨⟨i,w⟩,fun h => hr (h hw)⟩

variable [Fintype ι]

local instance marked_finite (F : Frame β ι) (m : β → Prop) (q : Space ι) (k : ℕ) :
    Finite (markedBox F m q k) := by
  unfold markedBox
  infer_instance

theorem special_growth (hz : ∀ j, 0 ≤ z j) (hm : ∃ i, m i ∧ 0 < z i)
    (hc : ∀ i, replaceAt F (G i) z i.val) (ht : ∀ i j, (G i).coord q j ≠ 0) :
    special F m q k +
        (if outside z (F.coord q) < k ∧ k < outside z (F.coord q) + (posRays z).card
          then 1 else 0) ≤
      ∑ i : posRays z, special (G i) (fun j => m j ∨ j = i.val) q k := by
  choose f he hp using marked_image (k := k) hz hm hc ht
  have inj : Function.Injective f := by
    intro x y h
    apply residue_injective
    rw [← he x,← he y,h]
  unfold special
  rw [← Nat.card_sigma (β := fun i : posRays z =>
    markedBox (G i) (fun j => m j ∨ j = i.val) q k)]
  let _ := Fintype.ofFinite (markedBox F m q k)
  let _ := Fintype.ofFinite (Children G m q k)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  split
  · next h =>
    obtain ⟨w,hw⟩ := additional_corner (m := m) hz hc ht h
    exact Fintype.card_lt_of_injective_of_notMem (b := w) f inj
      (by rintro ⟨y,rfl⟩; exact hw (hp y))
  rw [add_zero]
  exact Fintype.card_le_of_injective f inj

end Stellar

variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq β]

theorem refine_special (F : Frame β ι) (m : β → Prop) (q : Space ι) (k : ℕ)
    (z : β → ℝ) (G : posRays z → Frame β ι) (hz : ∀ i, 0 ≤ z i)
    (_hn : 2 ≤ (posRays z).card) (hm : ∃ i, m i ∧ 0 < z i)
    (_hv : ∀ (i : posRays z) j, j ≠ i.val → (G i).vertices j = F.vertices j)
    (hc : ∀ (i : posRays z) (x : Space ι) j, (G i).coord x j =
      if j = i.val then F.coord x j / z j else F.coord x j - (F.coord x i / z i) * z j)
    (_ht : ∀ j, F.coord q j ≠ 0) (ht' : ∀ i j, (G i).coord q j ≠ 0) :
    special F m q k +
        (if outside z (F.coord q) < k ∧ k < outside z (F.coord q) + (posRays z).card
          then 1 else 0) ≤
      ∑ i : posRays z, special (G i) (fun j => m j ∨ j = i.val) q k := by
  apply Stellar.special_growth hz hm _ ht'
  intro i x
  exact ⟨(hc i x i).trans (ite_eq_left rfl),fun j hj => (hc i x j).trans (ite_eq_right hj)⟩

end AlgebraicLifting.HStarV7
