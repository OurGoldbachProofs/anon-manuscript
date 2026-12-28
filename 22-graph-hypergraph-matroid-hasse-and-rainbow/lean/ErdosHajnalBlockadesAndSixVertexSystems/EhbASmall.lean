import ErdosHajnalBlockadesAndSixVertexSystems.EhbACograph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type} {G : SimpleGraph V}

/-- An embedding exhausts the target if the target has at most the
order of the source. This also covers an empty source. -/
theorem reverse_embedding [Finite U] [Finite V] {H : SimpleGraph U}
    (e : SimpleGraph.Embedding H G) (hn : Nat.card V ≤ Nat.card U) :
    Nonempty (SimpleGraph.Embedding G H) := by
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hn
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, le_antisymm (Fintype.card_le_of_injective _ e.injective) hn⟩
  let iso : SimpleGraph.Iso H G := ⟨Equiv.ofBijective _ hb, e.map_rel_iff⟩
  exact ⟨iso.symm.toEmbedding⟩

theorem cograph_order [Fintype V] (hf : InducedFree (SimpleGraph.pathGraph 4) G) :
    Fintype.card V ≤ homNum G ^ 2 := by
  rw [← Nat.card_eq_fintype_card, pow_two, homNum_eq]
  exact (cograph_product hf).trans (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))

theorem path4_half : HasEHWith (SimpleGraph.pathGraph 4) (1 / 2) := by
  have h : PolynomialEH (SimpleGraph.pathGraph 4) 2 := fun _ hf => cograph_order hf
  simpa only [Nat.cast_ofNat, one_div] using
    (ehWith_iff_polynomial (by decide : 0 < 2)).mpr h

theorem eh_path4 : HasEH (SimpleGraph.pathGraph 4) := ⟨_, path4_half⟩

/-- Every forbidden graph on at most four vertices satisfies the conjecture.
A non-cograph in this range must be isomorphic to P₄. -/
theorem eh_le_four [Finite V] (H : SimpleGraph V) (hn : Nat.card V ≤ 4) : HasEH H := by
  by_cases hf : InducedFree (SimpleGraph.pathGraph 4) H
  · exact eh_cograph hf
  · obtain ⟨e⟩ := Classical.byContradiction hf
    obtain ⟨i⟩ := reverse_embedding e (by simpa only [Nat.card_fin] using hn)
    exact eh_mono i eh_path4

theorem eh_four_labels {n : ℕ} (hn : n ≤ 4) (H : SimpleGraph (Fin n)) : HasEH H :=
  eh_le_four H (by simpa only [Nat.card_fin] using hn)

end Ehb
