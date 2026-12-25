import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Genus2.Greedy
open Module Submodule LinearMap

variable {F A U : Type} [Field F] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- During restoration the local image need only be isotropic.
Unrestored places may still carry their common intersection. -/
theorem reducedBound {B : LinearMap.BilinForm F U} (nd : B.Nondegenerate) (refl : B.IsRefl)
    {W K : Submodule F U} (hw : W ≤ B.orthogonal W) (hk : K ≤ B.orthogonal K) :
    2 * finrank F (reduced B W K) + 2 * finrank F K ≤ finrank F U := by
  let D := W ⊓ B.orthogonal K
  have hi : D ⊔ K ≤ B.orthogonal (D ⊔ K) := by
    rw [perpSup]
    refine sup_le (le_inf ?_ inf_le_right) (le_inf ?_ hk)
    · intro x hx
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
        LinearMap.BilinForm.mem_orthogonal_iff.mp (hw hx.1) y hy.1
    · intro x hx
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
        refl _ _ (LinearMap.BilinForm.mem_orthogonal_iff.mp hy.2 x hx)
  have h₁ := dimensionPerp nd (D ⊔ K)
  have h₂ := finrank_mono hi
  have h₃ := finrank_sup_add_finrank_inf_eq D K
  have h₄ := quotientRank D K
  change 2 * finrank F (D.map K.mkQ) + _ ≤ _
  omega

/-- The rank of a pair is the codimension of its common intersection
in one Lagrangian. Endpoints need not be distinct. -/
structure Pair (B : LinearMap.BilinForm F U) where
  L : Bool → Submodule F U
  isotropic : ∀ b, L b ≤ B.orthogonal (L b)
  half : ∀ b, 2 * finrank F (L b) = finrank F U

namespace Pair
variable {B : LinearMap.BilinForm F U} (D : Pair B)

def common := D.L false ⊓ D.L true

def rank := finrank F (D.L false) - finrank F D.common

omit [FiniteDimensional F U] in
theorem le (b : Bool) : D.common ≤ D.L b := by
  cases b
  · exact inf_le_left
  · exact inf_le_right

theorem cost (nd : B.Nondegenerate) (refl : B.IsRefl)
    {W : Submodule F U} (hw : W ≤ B.orthogonal W) :
    ∃ b, finrank F (W ⊓ D.L b : Submodule F U) ≤
      finrank F (W ⊓ D.common : Submodule F U) + D.rank / 2 := by
  let K := D.common
  have hp (b) : D.L b ≤ B.orthogonal K := by
    intro x hx
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
      LinearMap.BilinForm.mem_orthogonal_iff.mp (D.isotropic b hx) y (D.le b hy)
  have dis : Disjoint ((D.L false).map K.mkQ) ((D.L true).map K.mkQ) := by
    rw [disjoint_iff, ← imageMeet (show ker K.mkQ ≤ D.L true by simpa using D.le true)]
    apply bot_unique
    rw [map_le_iff_le_comap]
    change K ≤ ker K.mkQ
    rw [Submodule.ker_mkQ]
  have h := endpointSum (reduced B W K) _ _ dis
  have hh := reducedBound nd refl hw (K := K) ((D.le false).trans (hp false))
  have hr := D.half false
  change ∃ b, _ ≤ finrank F (W ⊓ K : Submodule F U) +
    (finrank F (D.L false) - finrank F K) / 2
  have ha (b) := reduction B W K (D.L b) (D.le b) (hp b)
  by_cases ht : finrank F ((reduced B W K) ⊓ (D.L false).map K.mkQ : Submodule F _) ≤
      (finrank F (D.L false) - finrank F K) / 2
  · exact ⟨false,by rw [ha]; omega⟩
  · exact ⟨true,by rw [ha]; omega⟩

end Pair

omit [FiniteDimensional F U] in
theorem impose (π : A →ₗ[F] U) (S : Submodule F A) (L : Submodule F U) :
    finrank F (S ⊓ L.comap π : Submodule F A) =
      finrank F (S.map π ⊓ L : Submodule F U) + finrank F (S ⊓ ker π : Submodule F A) := by
  have hn : ker π ≤ L.comap π := fun _ hx => show π _ ∈ L from (mem_ker.mp hx).symm ▸ L.zero_mem
  have he : (S ⊓ L.comap π).map π = S.map π ⊓ L := by
    rw [imageMeet hn, map_comap_eq, ← inf_assoc, inf_eq_left.mpr (map_le_range)]
  have h := restrictedRank π (S ⊓ L.comap π)
  rw [he,inf_assoc,inf_eq_right.mpr hn] at h
  exact h.symm

end TwistCompatibility.Genus2.Greedy
