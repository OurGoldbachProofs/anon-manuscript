import CondensedCrown.EndCross

/-! Finite residue maps on actual endomorphisms of the adic object. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


abbrev Scalar (p : ℕ) := End (Adic p)
abbrev Digit (p n : ℕ) := Level (fixedBase p) n

lemma at_one (f : Adic p ⟶ Adic p) : testOne p f = pointOne p ≫ f := by
  have e : single Z 0 = start := by
    apply Pi.hom_ext
    intro i
    change _ ≫ coord Z i = start ≫ prodπ i
    simp only [single_coord,start_proj,eq_comm (a := i)]
  change dirac 0 ≫ _ ≫ f = (atUnit.hom ≫ start ≫ _) ≫ f
  rw [← dirac_single,e,Category.assoc,Category.assoc,Category.assoc]

lemma residue_one (p n : ℕ) : initial p _ (reduction (fixedBase p) n) = 1 := by
  have e := testOne_eval (𝟙 (Adic p)) n PUnit.unit
  rw [Category.id_comp,at_one,Category.comp_id,pointOne,Crt.diagonal_residues,onePointArrow,
    dirac_proj,ite_eq_left rfl,Int.cast_one] at e
  exact e.symm

def coefficient (p n : ℕ) : Scalar p →+ Digit p n :=
  AddMonoidHom.mk' (fun f => initial p _ (f.asHom ≫ reduction (fixedBase p) n))
    (by
      intro f g
      change initial p _ ((f.asHom + g.asHom) ≫ _) = _
      rw [Preadditive.add_comp,map_add])

lemma digit_formula (n : ℕ) (f : Scalar p) :
    coefficient p n f = residues (testOne p f.asHom) n PUnit.unit :=
  (testOne_eval _ _ _).symm

lemma multiply (n : ℕ) (f g : Scalar p) :
    coefficient p n (f * g) = coefficient p n f * coefficient p n g := by
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (coefficient p n f)
  have e : f.asHom ≫ reduction (fixedBase p) n = z • reduction (fixedBase p) n := by
    apply initial_injective (p := p)
    rw [map_zsmul,residue_one,zsmul_eq_mul,mul_one,hz]
    rfl
  change initial p _ ((g.asHom ≫ f.asHom) ≫ _) = _
  rw [Category.assoc,e,Preadditive.comp_zsmul,map_zsmul,zsmul_eq_mul,hz]
  rfl

def digit (p n : ℕ) : Scalar p →+* Digit p n where
  __ := coefficient p n
  map_one' := by
    change initial p _ (𝟙 _ ≫ _) = _
    rw [Category.id_comp,residue_one]
  map_mul' := multiply n

lemma digit_spec (n : ℕ) (f : Scalar p) :
    digit p n f = residues (pointOne p ≫ f.asHom) n PUnit.unit := by
  rw [← at_one]
  exact digit_formula _ _

lemma digit_def (n : ℕ) (f : Scalar p) :
    digit p n f = initial p _ (f.asHom ≫ reduction (fixedBase p) n) := rfl

lemma digit_ext (hp : 2 ≤ p) {f g : Scalar p}
    (h : ∀ n, digit p n f = digit p n g) : f = g :=
  End.ext (reduction_ext (w := fixedBase p) (fun _ => hp)
    (fun n => initial_injective (p := p) (h n)))

lemma commute_scalar (hp : 2 ≤ p) (f g : Scalar p) : f * g = g * f := by
  apply digit_ext hp
  intro n
  rw [map_mul,map_mul,mul_comm]

theorem compatible_scalar (hp : 2 ≤ p) (x : ∀ n, Digit p n)
    (hc : ∀ n, transition (fixedBase p) n (x (n+1)) = x n) :
    ∃ f : Scalar p, ∀ n, digit p n f = x n := by
  let y : Family (fixedBase p) Point := fun n => LocallyConstant.const _ (x n)
  have hy : Compatible y := fun n _ => hc n
  obtain ⟨v,hv⟩ := residues_surjective (fun _ => hp) hy
  obtain ⟨f,hf⟩ := testOne_onto hp v
  refine ⟨End.of f,fun n => ?_⟩
  rw [digit_spec,← at_one]
  change residues (testOne p f) _ _ = _
  rw [hf,hv]
  rfl

end CondensedCrown.Corona
