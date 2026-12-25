import TwistCompatibility.Genus2.Family.Surplus

noncomputable section
namespace TwistCompatibility.Genus2.Family

open LinearMap Module Submodule

local notation "𝔹" => ZMod 2

variable {U ι : Type} [AddCommGroup U] [Module 𝔹 U]
variable {k : ι → ℕ} {loc : ∀ i, U →ₗ[𝔹] Fiber (k i)}
  {L : ∀ i, Submodule 𝔹 (Fiber (k i))} {S : Finset ι} {q : ι}

/-- Inputs for recovering a local condition by reciprocity. Only pairings
against global torsion classes need to satisfy the reciprocity equation. -/
structure Deletion (loc : ∀ i, U →ₗ[𝔹] Fiber (k i))
    (L : ∀ i, Submodule 𝔹 (Fiber (k i))) (S : Finset ι) (q : ι) where
  mem : q ∈ S
  valuation : Fiber (k q) →ₗ[𝔹] V
  T : Submodule 𝔹 U
  localT : T ≤ Sel loc L S
  dim : finrank 𝔹 (L q) = 4
  full : (T.map (loc q)).map valuation = ⊤
  forms : ∀ i, LinearMap.BilinForm 𝔹 (Fiber (k i))
  orthogonal : ∀ i ∈ S, L i ≤ (forms i).orthogonal (L i)
  maximal : (forms q).orthogonal (L q) ≤ L q
  reciprocity : ∀ x t, t ∈ T → (∑ i ∈ S, forms i (loc i t) (loc i x)) = 0

namespace Deletion
variable (D : Deletion loc L S q)

theorem torsion_image : D.T.map (loc q) = L q := by
  have h : D.T.map (loc q) ≤ L q := by
    rintro _ ⟨t,ht,rfl⟩
    exact (sel_iff loc L).mp (D.localT ht) q D.mem
  have hl := finrank_map_le D.valuation (D.T.map (loc q))
  rw [D.full, finrank_top, show finrank 𝔹 V = 4 by simp [V]] at hl
  apply eq_of_le_of_finrank_eq h
  exact (finrank_mono h).antisymm (D.dim.symm ▸ hl)

include D in
theorem recover [DecidableEq ι] : Sel loc L (S.erase q) = Sel loc L S := by
  ext x
  rw [sel_iff, sel_iff]
  constructor
  · intro hx i hi
    by_cases h : i = q
    · subst i
      apply D.maximal
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      rw [← D.torsion_image] at hy
      obtain ⟨t,ht,rfl⟩ := hy
      have he := D.reciprocity x t ht
      rw [Finset.sum_eq_single q] at he
      · exact he
      · intro j hj hne
        have hs := D.orthogonal j hj (hx j (Finset.mem_erase.mpr ⟨hne,hj⟩))
        exact LinearMap.BilinForm.mem_orthogonal_iff.mp hs _ ((sel_iff loc L).mp (D.localT ht) j hj)
      · exact fun h => False.elim (h D.mem)
    · exact hx i (Finset.mem_erase.mpr ⟨h,hi⟩)
  · exact fun h i hi => h _ (Finset.mem_of_mem_erase hi)

variable [FiniteDimensional 𝔹 U]

theorem split :
    finrank 𝔹 (Sel loc L S) = 4 + finrank 𝔹
      (Sel loc L S ⊓ ker (D.valuation.comp (loc q)) : Submodule 𝔹 U) := by
  have hu : (Sel loc L S).map (D.valuation.comp (loc q)) = ⊤ := by
    rw [Submodule.map_comp]
    exact top_unique (D.full.ge.trans (map_mono (map_mono D.localT)))
  have h := restrictedRank (D.valuation.comp (loc q)) (Sel loc L S)
  rw [hu, finrank_top, show finrank 𝔹 V = 4 by simp [V]] at h
  exact h.symm

/-- The unramified variables at one deleted place survive independently of all four torsion
directions. No truncation of a negative excess enters this statement. -/
theorem improved [DecidableEq ι] (X : Submodule 𝔹 U)
    (hU : X ≤ ker (D.valuation.comp (loc q)))
    (dim : finrank 𝔹 X = ∑ i ∈ S.erase q, k i)
    (h : ∀ i ∈ S.erase q, Admissible (L i))
    (hx : ∀ i ∈ S.erase q, X.map (loc i) ≤ plane (k i)) :
    4 + ∑ i ∈ S.erase q, surplus (L i) ≤ finrank 𝔹 (Sel loc L S) := by
  have ht := global_surplus loc L (S.erase q) X dim h hx
  rw [D.recover] at ht
  rw [D.split]
  exact Nat.add_le_add_left (ht.trans (finrank_mono (inf_le_inf le_rfl hU))) _

end Deletion

end TwistCompatibility.Genus2.Family
