import LabuteMildnessAndTameGaloisSystems.LmtSupportTest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {V F : Type} [Field F]

def PathTwo (L : V → V → F) : Prop :=
  ∃ i j k, i ≠ j ∧ k ≠ j ∧ i ≠ k ∧ L i j ≠ 0 ∧ L j k ≠ 0

def extractCut (L : V → V → F) (s : Set V) : CrossData s (↥(sᶜ)) F :=
  ⟨fun i j => L i j, fun i j => L j i⟩

def ColumnPossible (L : V → V → F) : Prop :=
  ∃ s : Set V, ∃ u v, Rigid (attachColumn (extractCut L s) u v)

theorem singleton_of_path (L : V → V → F) (h : PathTwo L) :
    ∃ j : V, ∃ u v, Rigid (attachColumn (extractCut L {t | t ≠ j}) u v) := by
  classical
  obtain ⟨i,j,k,ij,kj,ik,a,b⟩ := h
  let s : Set V := {t | t ≠ j}
  let I : s := ⟨i,ij⟩
  let K : s := ⟨k,kj⟩
  let J : ↥(sᶜ) := ⟨j,fun t => t rfl⟩
  refine ⟨j,(one_vertex_support _).mpr ⟨?_,I,J,a,Or.inr ⟨K,?_,b⟩⟩⟩
  · rintro ⟨v,hv⟩
    have e : v = j := of_not_not hv
    subst v
    exact ⟨K,b⟩
  · exact fun t => ik (congrArg Subtype.val t.symm)

theorem path_criterion (L : V → V → F) : ColumnPossible L ↔ PathTwo L := by
  classical
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨vis,i,j,ij,e⟩ := (one_vertex_support _).mp h
    have key : ∃ k : s, k ≠ i ∧ L j k ≠ 0 := by
      rcases e with a|a
      · obtain ⟨k,hk⟩ := vis j
        exact ⟨k,fun t => hk (t.symm ▸ a),hk⟩
      · exact a
    obtain ⟨k,ne,b⟩ := key
    exact ⟨i,j,k,fun t => j.property (t ▸ i.property),fun t => j.property (t ▸ k.property),
      fun t => ne (Subtype.ext t.symm),ij,b⟩
  · intro h
    obtain ⟨j,e⟩ := singleton_of_path L h
    exact ⟨_,e⟩

end LabuteMildnessAndTameGaloisSystems

end
