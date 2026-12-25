import CondensedDeepExt.CrtIsomorphism
import CondensedDeep.Diagonal

/-! Compatibility with the integer diagonal and its cokernel. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt.Crt
local notation "Fr" => LiquidNullSequence.Free
variable {T U : LightProfinite.{0}}
open MonoidalCategory

lemma start_prefix (w : ℕ → ℕ) (u : Fr T ⟶ 𝟙_ LightCondAb) (n : ℕ) (t : T) :
    prefixSum w (prodCoeffs T (u ≫ start)) (n+1) t = unitCoeffs T u t := by
  induction n with
  | zero =>
    rw [prefix_eval, prodCoeffs_apply, Category.assoc, start_proj,
      ite_eq_left rfl, Category.comp_id]
    change (0 : ℤ) + ((1 : ℕ) : ℤ) * unitCoeffs T u t = _
    simp
  | succ n ih =>
    rw [prefix_eval, ih, prodCoeffs_apply, Category.assoc, start_proj,
      ite_eq_right (Nat.succ_ne_zero _), comp_zero, map_zero]
    change unitCoeffs T u t + _ * (0 : ℤ) = _
    rw [mul_zero, add_zero]

lemma diagonal_residues (w : ℕ → ℕ) (u : Fr T ⟶ 𝟙_ LightCondAb) (n : ℕ) (t : T) :
    residues (u ≫ diagonal w) n t = ((unitCoeffs T u t : ℤ) : ZMod (place w n)) := by
  cases n with
  | zero =>
    have h := ZMod.subsingleton_iff.mpr (show place w 0 = 1 from rfl)
    exact h.elim _ _
  | succ n =>
    rw [residues, diagonal, ← Category.assoc u, reduction_eval, start_prefix]

lemma diagonal_component (p : Nat.Primes) (u : Fr T ⟶ 𝟙_ LightCondAb) :
    component p (u ≫ diagonal factorialBase) = u ≫ diagonal (primeBase p) := by
  apply section_ext (prime_lower p)
  intro i t
  rw [component_spec, diagonal_residues]
  change red (factorial_multiple (place_pos (prime_lower p) i)) (residues (u ≫ diagonal factorialBase) _ t) = _
  rw [diagonal_residues, map_intCast]

def productDiagonal : 𝟙_ LightCondAb ⟶ ∏ᶜ factors :=
  Pi.lift (fun p => diagonal (primeBase p))

theorem profiniteIso_diagonal :
    diagonal factorialBase ≫ profiniteIso.hom = productDiagonal := by
  apply hom_ext_freeSections
  intro T u
  rw [← Category.assoc]
  apply Pi.hom_ext
  intro p
  change ((u ≫ diagonal factorialBase) ≫ project) ≫ Pi.π factors p = _
  rw [project_π, Category.assoc u productDiagonal, productDiagonal, Pi.lift_comp_π,
    diagonal_component]

def quotientIso : AdelicQuotient ≅ cokernel productDiagonal := by
  have h := (diagonal_sequence factorial_lower).epi_g
  exact ((diagonal_sequence factorial_lower).exact.gIsCokernel.coconePointUniqueUpToIso
    (cokernelIsCokernel (diagonal factorialBase))) ≪≫
    cokernel.mapIso _ _ (Iso.refl _) profiniteIso
      (by rw [profiniteIso_diagonal, Iso.refl_hom, Category.id_comp])

end CondensedDeepExt.Crt
