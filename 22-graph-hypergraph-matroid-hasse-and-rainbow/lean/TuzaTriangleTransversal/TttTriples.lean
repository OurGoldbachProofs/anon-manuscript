import TuzaTriangleTransversal.TttSmall
import Mathlib.Algebra.Group.Fin.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

abbrev ThreeParts (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c

variable {a b c : ℕ}

def partIndex : ThreeParts a b c → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

def completeThree (a b c : ℕ) : SimpleGraph (ThreeParts a b c) where
  Adj x y := partIndex x ≠ partIndex y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def rowEdge (c : ℕ) (p : Fin a × Fin b) : Edge (ThreeParts a b c) :=
  s(Sum.inl p.1,Sum.inr (Sum.inl p.2))

theorem row_cover (a b c : ℕ) : tau (graphFamily (completeThree a b c)) ≤ a * b := by
  let C := (Finset.univ : Finset (Fin a × Fin b)).image (rowEdge c)
  have h : Hits C (graphFamily (completeThree a b c)) := by
    intro t ht
    obtain ⟨x,y,z,u,v,w,rfl⟩ := mem_graphFamily.mp ht
    rcases x with i|j|k <;> rcases y with l|m|n <;> rcases z with o|p|q <;>
      simp [completeThree,partIndex] at u v w
    all_goals
      apply Finset.not_disjoint_iff.mpr
      let hi : Fin a := by assumption
      let hj : Fin b := by assumption
      refine ⟨rowEdge c (hi,hj),?_,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      simp [rowEdge,mem_face,hi,hj]
  exact (cover_le h).trans (Finset.card_image_le.trans (by simp))


def latinFace (ha : a ≤ c) (hb : b ≤ c) (p : Fin a × Fin b) :
    Finset (Edge (ThreeParts a b c)) :=
  face (.inl p.1) (.inr (.inl p.2)) (.inr (.inr (Fin.castLE ha p.1 + Fin.castLE hb p.2)))

theorem latin_meet (ha : a ≤ c) (hb : b ≤ c) {p r : Fin a × Fin b}
    (hd : ¬ Disjoint (latinFace ha hb p) (latinFace ha hb r)) : p = r := by
  obtain ⟨e,h,h'⟩ := Finset.not_disjoint_iff.mp hd
  simp only [latinFace,mem_face] at h h'
  rcases h with rfl|rfl|rfl <;> simp at h'
  · exact Prod.ext h'.1 h'.2
  · have k := h'.2
    rw [h'.1] at k
    exact Prod.ext h'.1 (Fin.castLE_injective hb (add_left_cancel k))
  · have k := h'.2
    rw [h'.1] at k
    exact Prod.ext (Fin.castLE_injective ha (add_right_cancel k)) h'.1

theorem latin_packing (ha : a ≤ c) (hb : b ≤ c) :
    a * b ≤ nu (graphFamily (completeThree a b c)) := by
  let P := Finset.univ.image (latinFace ha hb)
  have sub : P ⊆ graphFamily (completeThree a b c) := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    apply mem_graphFamily.mpr
    unfold latinFace
    refine ⟨_,_,_,?_,?_,?_,rfl⟩ <;> simp [completeThree,partIndex]
  have hp : Packs P := by
    intro t ht u hu hn
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hu
    by_contra hd
    exact hn (congrArg _ (latin_meet ha hb hd))
  have inj : Function.Injective (latinFace ha hb) := by
    intro p r he
    apply latin_meet ha hb
    rw [he]
    exact Finset.not_disjoint_iff.mpr ⟨rowEdge c r,by simp [latinFace,rowEdge,face],
      by simp [latinFace,rowEdge,face]⟩
  have h := pack_le sub hp
  unfold P at h
  rw [Finset.card_image_of_injective _ inj] at h
  simpa using h

theorem complete_tripartite (ha : a ≤ c) (hb : b ≤ c) :
    nu (graphFamily (completeThree a b c)) = a * b ∧
    tau (graphFamily (completeThree a b c)) = a * b := by
  have h := row_cover a b c
  have hl := nu_le_tau (graph_tri (completeThree a b c)).proper
  have lo : a * b ≤ nu (graphFamily (completeThree a b c)) := by
    exact latin_packing ha hb
  omega

theorem triangle_exact :
    nu (graphFamily (completeThree 1 1 1)) = 1 ∧ tau (graphFamily (completeThree 1 1 1)) = 1 :=
  complete_tripartite le_rfl le_rfl

end TuzaTriangleTransversal
