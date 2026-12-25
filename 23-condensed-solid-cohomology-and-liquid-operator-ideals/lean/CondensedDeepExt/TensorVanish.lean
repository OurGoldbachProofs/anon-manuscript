import CondensedDeepExt.TensorProjection
import CondensedDeepExt.TensorTest
import CondensedDeepExt.Carry

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

local notation "U" => ProdZ
variable {X : A} {d : U ⟶ U}

lemma covanish (Y : DSolid) {S : ShortComplex A} (hs : S.ShortExact) :
    IsZero (Y ⊗ D₀ S.X₃) ↔ IsIso (Y ◁ fromHeart.map S.f) := by
  let := (solidLeft Y).shift
  have := (solidLeft Y).triangulated
  exact Triangle.isZero₃_iff_isIso₁ _
    ((Lsolid ⋙ tensorLeft Y).map_distinguished _ hs.singleTriangle_distinguished)

lemma absorb (hx : IsLightSolid X) (hd : Mono d)
    (h : IsIso ((coeff (D₀ X) 0).map d)) : IsZero (D₀ X ⊗ D₀ (cokernel d)) := by
  apply (covanish (D₀ X) (presentation_exact hd)).mpr
  have hi : IsIso (embedSolid.map (D₀ X ◁ fromHeart.map d)) := by
    apply (DerivedCategory.isIso_iff A _).mpr
    intro n
    by_cases e : n = 0
    · subst n
      exact h
    exact (off_zero hx e).isIso (off_zero hx e) _
  exact isIso_of_reflects_iso (D₀ X ◁ fromHeart.map d) embedSolid

lemma factorial_zero {w : ℕ → ℕ} (hw : ∀ i, 2 ≤ w i) :
    IsZero (D₀ (Completion w) ⊗ D₀ AdelicQuotient) :=
  absorb (completion_solid hw) (tower_mono factorial_lower)
    (tower_iso (presented_reads (radix_mono hw)) (scalarIso _ (completion_solid hw))
      (fun T => Carry.factorial_general T hw))

lemma adic_zero {p : ℕ} (hp : 2 ≤ p) :
    IsZero (D₀ (Adic p) ⊗ D₀ (CondensedDeep.Circle (fun _ => p))) :=
  absorb (completion_solid (w := fun _ => p) (fun _ => hp))
    (tower_mono (w := fun _ => p) (fun _ => hp))
    (tower_iso (presented_reads (radix_mono (w := fun _ => p) (fun _ => hp)))
      (scalarIso _ (completion_solid (w := fun _ => p) (fun _ => hp)))
      (fun T => Carry.adic_difference T p hp))

theorem adic_coprime {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Nat.Coprime p q) :
    IsZero (D₀ (Adic q) ⊗ D₀ (Adic p)) :=
  absorb (completion_solid (w := fun _ => q) (fun _ => hq))
    (radix_mono (w := fun _ => p) (fun _ => hp))
    (radix_iso (presented_reads (radix_mono (w := fun _ => q) (fun _ => hq)))
      (scalarIso _ (completion_solid (w := fun _ => q) (fun _ => hq))) p
      (fun T => Carry.cross_carry T p q hq h))

end CondensedDeepExt.Solid
