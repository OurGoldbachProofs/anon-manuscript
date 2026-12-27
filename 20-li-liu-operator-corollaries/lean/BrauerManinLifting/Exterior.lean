import BrauerManinLifting.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Knot
open Module Submodule exteriorPower
noncomputable section
variable {K G I : Type} [Field K] [AddCommGroup G] [Module K G]

def contribution (D : Submodule K G) : Submodule K (⋀[K]^2 G) :=
  LinearMap.range (exteriorPower.map 2 D.subtype)

theorem pairing (D : I → Submodule K G) (f : G [⋀^Fin 2]→ₗ[K] K) :
    alternatingMapLinearEquiv f ∈ (localWedges D).dualAnnihilator ↔
      ∀ i (v : Fin 2 → D i), f ((D i).subtype ∘ v) = 0 := by
  rw [mem_dualAnnihilator]
  constructor
  · intro h i v
    rw [← alternatingMapLinearEquiv_apply_ιMulti,← map_apply_ιMulti]
    exact h _ (mem_iSup_of_mem i (LinearMap.mem_range_self _ _))
  intro h x hx
  suffices e : localWedges D ≤ LinearMap.ker (alternatingMapLinearEquiv f) from e hx
  apply iSup_le
  intro i
  let L := (alternatingMapLinearEquiv f).comp (exteriorPower.map 2 (D i).subtype)
  have ker : (⊤ : Submodule K (⋀[K]^2 ↥(D i))) ≤ LinearMap.ker L := by
    rw [← ιMulti_span K 2 ↥(D i),span_le]
    rintro _ ⟨v,rfl⟩
    change L _ = 0
    rw [show L = _ from rfl,LinearMap.comp_apply,map_apply_ιMulti,
      alternatingMapLinearEquiv_apply_ιMulti]
    exact h i v
  rintro _ ⟨v,rfl⟩
  exact ker (show v ∈ (⊤ : Submodule K _) from trivial)

variable [FiniteDimensional K G]

theorem local_dimension (D : Submodule K G) :
    finrank K ↥(contribution D) = (finrank K D).choose 2 := by
  unfold contribution
  rw [LinearMap.finrank_range_of_inj (map_injective_field D.injective_subtype),
    exteriorPower.finrank_eq]

theorem cyclic (D : Submodule K G) (h : finrank K D ≤ 1) :
    contribution D = ⊥ := by
  rw [← Submodule.finrank_eq_zero,local_dimension]
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem line (D : Submodule K G) (u : Fin 2 → G) (h : ∀ j, u j ∈ D)
    (hd : finrank K D ≤ 2) (nz : ιMulti K 2 u ≠ 0) :
    contribution D = K ∙ (ιMulti K 2 u) := by
  have le : K ∙ (ιMulti K 2 u) ≤ contribution D := by
    rw [span_singleton_le_iff_mem]
    refine ⟨ιMulti K 2 (fun j => ⟨u j,h j⟩),?_⟩
    rw [map_apply_ιMulti]
    rfl
  apply Eq.symm
  apply eq_of_le_of_finrank_eq le
  apply le_antisymm (Submodule.finrank_mono le)
  rw [finrank_span_singleton nz,local_dimension]
  generalize finrank K ↥D = n at *
  interval_cases n <;> decide

theorem balance (D : I → Submodule K G) :
    finrank K ((⋀[K]^2 G) ⧸ localWedges D) + finrank K ↥(localWedges D) =
      (finrank K G).choose 2 := by
  rw [finrank_quotient_add_finrank,exteriorPower.finrank_eq]

theorem unramified (D : I → Submodule K G) (h : ∀ i, finrank K (D i) ≤ 1) :
    localWedges D = ⊥ := by
  exact bot_unique (iSup_le fun i => (cyclic (D i) (h i)).le)

theorem cyclic_extension (D : I → Submodule K G) (h : finrank K G ≤ 1) :
    finrank K ((⋀[K]^2 G) ⧸ localWedges D) = 0 := by
  have e := balance D
  rw [Nat.choose_eq_zero_of_lt (show finrank K G < 2 by omega)] at e
  omega

theorem full_place (D : I → Submodule K G) (i : I) (h : D i = ⊤) :
    finrank K ((⋀[K]^2 G) ⧸ localWedges D) = 0 := by
  have le : contribution (D i) ≤ localWedges D := le_iSup (fun j => contribution (D j)) i
  have e := Submodule.finrank_mono le
  rw [local_dimension,h,finrank_top] at e
  have b := balance D
  omega

theorem plane (D : I → Submodule K G) (h : finrank K G = 2) :
    finrank K ((⋀[K]^2 G) ⧸ localWedges D) = 1 ↔ ∀ i, D i ≠ ⊤ := by
  constructor
  · intro e i hit
    rw [full_place D i hit] at e
    contradiction
  intro hD
  have sm (i : I) : finrank K (D i) ≤ 1 := by
    have b := (D i).finrank_le
    by_contra! bad
    exact hD i (eq_top_of_finrank_eq (by omega))
  have e := balance D
  rw [unramified D sm,h] at e
  rw [unramified D sm]
  simpa using e

/-- Select actual simple wedges from the exterior basis. Each selected
wedge is the entire contribution of a two-dimensional decomposition group. -/
theorem prescribe (K G : Type) [Field K] [AddCommGroup G] [Module K G] [FiniteDimensional K G]
    (d : ℕ) (bound : d ≤ (finrank K G).choose 2) :
    ∃ D : Fin ((finrank K G).choose 2 - d) → Submodule K G,
      (∀ i, finrank K (D i) = 2) ∧ finrank K ((⋀[K]^2 G) ⧸ localWedges D) = d := by
  classical
  let b := Module.finBasis K G
  let B := b.exteriorPower 2
  let s := (finrank K G).choose 2 - d
  let J := ↥(Set.powersetCard (Fin (finrank K G)) 2)
  have size : Fintype.card (Fin s) ≤ Fintype.card J := by
    rw [Fintype.card_fin,← finrank_eq_card_basis B,exteriorPower.finrank_eq]
    exact Nat.sub_le _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let u := fun i : Fin s => b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (e i))
  let D := fun i => span K (Set.range (u i))
  have dim (i : Fin s) : finrank K (D i) = 2 := by
    rw [show D i = _ from rfl,finrank_span_eq_card
      (b.linearIndependent.comp _ (Set.powersetCard.ofFinEmbEquiv.symm (e i)).injective)]
    exact Fintype.card_fin _
  have eq : localWedges D = span K (Set.range (B ∘ e)) := by
    rw [span_range_eq_iSup]
    apply iSup_congr
    intro i
    have f : B (e i) = ιMulti K 2 (u i) := basis_apply K 2 b (e i)
    rw [Function.comp_apply,f]
    exact line _ _ (fun j => subset_span (Set.mem_range_self j)) (dim i).le
      (f ▸ B.ne_zero (e i))
  have h := balance D
  rw [eq,finrank_span_eq_card (B.linearIndependent.comp e e.injective),Fintype.card_fin] at h
  refine ⟨D,dim,?_⟩
  rw [eq]
  unfold s at *
  omega

theorem sizes {p : ℕ} [Fact p.Prime] {V H W : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] [AddCommGroup H] [AddCommGroup W]
    (D : I → Submodule (ZMod p) V) (T : Tate D H W) :
    Nat.card H * Nat.card W = p ^ (finrank (ZMod p) V).choose 2 := by
  rw [Nat.card_congr T.knot.toEquiv,Nat.card_congr T.defect.toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod p),Module.natCard_eq_pow_finrank (K := ZMod p) (V := ↥(localWedges D)),
    ← pow_add,balance,Nat.card_eq_fintype_card,ZMod.card]

end
end Knot

end BrauerManinLifting
