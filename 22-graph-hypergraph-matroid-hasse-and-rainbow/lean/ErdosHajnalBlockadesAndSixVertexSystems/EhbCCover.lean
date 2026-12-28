import ErdosHajnalBlockadesAndSixVertexSystems.EhbCColumns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {n x : ℕ} {S T : List ℕ}

def Covers (n : ℕ) (S : List ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ x ∈ S, Same (graph n x) G

def ExtendsTo (n x : ℕ) (T : List ℕ) : Prop :=
  ∀ t, t < 2^n → ∃ y ∈ T, Same (graph (n+1) (appendCode n x t)) (graph (n+1) y)

theorem row_sound {tape : List ℕ} (h : rowCheck n x T tape = true) :
    ExtendsTo n x T := by
  intro t ht
  unfold rowCheck at h
  rw [Bool.and_eq_true] at h
  have a := every_iff.mp h.2 t ht
  dsimp only at a
  rw [Bool.and_eq_true] at a
  exact ⟨_, List.contains_iff_mem.mp a.1,
    match_iso a.2⟩

theorem cover_induction (base : Covers n S)
    (size : S.all (fun x => x < 2 ^ start n) = true)
    (rows : ∀ x ∈ S, ExtendsTo n x T) : Covers (n+1) T := by
  intro G
  obtain ⟨x, hx, ⟨e⟩⟩ := base (G.comap Fin.castSucc)
  have h := of_decide_eq_true (List.all_eq_true.mp size x hx)
  obtain ⟨t, ht, ⟨u⟩⟩ := column_lift G h e
  obtain ⟨y, hy, ⟨v⟩⟩ := rows x hx t ht
  exact ⟨y, hy, ⟨v.symm.trans u⟩⟩

theorem cover_empty : Covers 0 [0] := by
  intro G
  refine ⟨0, by simp, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
  intro i
  exact Fin.elim0 i

end Ehb
