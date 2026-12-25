import CondensedAnalytic.LiquidTheory.NullFamily

/-! The image of the binary cube in the integer product.
Coordinatewise compact bounds alone do not suffice. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ

abbrev Cube := LightProfinite.of (ℕ → Bool)

def digit (i : ℕ) : LocallyConstant Cube ℤ :=
  (LocallyConstant.eval (X := fun _ : ℕ => Bool) i).map (fun b => if b then 1 else 0)

def code : Fr Cube ⟶ Q := (prodCoeffs Cube).symm digit

abbrev Big := cokernel code
abbrev quotientMap : Q ⟶ Big := cokernel.π code
abbrev Bdd := Abelian.image code
abbrev incl : Bdd ⟶ Q := Abelian.image.ι code
abbrev cover : Fr Cube ⟶ Bdd := Abelian.factorThruImage code

lemma cover_incl : cover ≫ incl = code := Abelian.image.fac code

lemma incl_zero : incl ≫ quotientMap = 0 := kernel.condition _

lemma cube_coeff (n : ℕ) (x : Cube) :
    prodCoeffs Cube code n x = if x n then 1 else 0 := by
  rw [code, AddEquiv.apply_symm_apply]
  rfl

variable {T : LightProfinite.{0}}

def flag (a : ℕ → LocallyConstant T ℤ) (z : ℤ) : T ⟶ Cube :=
  CompHausLike.ofHom _ ⟨fun t n => decide (a n t = z),
    continuous_pi fun n => ((a n).isLocallyConstant.comp (fun u => decide (u = z))).continuous⟩

lemma flag_coeff (a : ℕ → LocallyConstant T ℤ) (z : ℤ) (n : ℕ) (x : T) :
    prodCoeffs T (FrMap (flag a z) ≫ code) n x = if a n x = z then 1 else 0 := by
  rw [prodCoeffs_natural_apply, cube_coeff]
  change (if decide (a n x = z) then (1 : ℤ) else 0) = _
  simp

theorem coeff_ext {f g : Fr T ⟶ Q}
    (h : ∀ (n : ℕ) (x : T), prodCoeffs T f n x = prodCoeffs T g n x) : f = g :=
  (prodCoeffs T).injective (funext fun n => LocallyConstant.ext (h n))

theorem binary_lift (f : Fr T ⟶ Q)
    (h : ∀ (n : ℕ) (x : T), prodCoeffs T f n x = 0 ∨ prodCoeffs T f n x = 1) :
    ∃ p : T ⟶ Cube, FrMap p ≫ code = f := by
  refine ⟨flag (prodCoeffs T f) 1, coeff_ext (fun n x => ?_)⟩
  rw [flag_coeff]
  rcases h n x with he|he <;> simp [he]

theorem finite_range_zero (f : Fr T ⟶ Q) (s : Finset ℤ)
    (h : ∀ (n : ℕ) (x : T), prodCoeffs T f n x ∈ s) : f ≫ quotientMap = 0 := by
  have he : f = ∑ z ∈ s, z • (FrMap (flag (prodCoeffs T f) z) ≫ code) := by
    apply coeff_ext
    intro n x
    change Atoms.read x n f = Atoms.read x n _
    rw [map_sum, Finset.sum_eq_single_of_mem (prodCoeffs T f n x) (h n x)]
    · rw [map_zsmul]
      change prodCoeffs T f n x = _ • prodCoeffs T _ n x
      rw [flag_coeff, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro z _ hz
      rw [map_zsmul]
      change z • prodCoeffs T _ n x = 0
      rw [flag_coeff, ite_eq_right hz.symm, smul_zero]
  rw [he, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro z _
  rw [Preadditive.zsmul_comp, Category.assoc, cokernel.condition, comp_zero, smul_zero]

theorem bounded_zero (f : Fr T ⟶ Q) (m : ℤ)
    (h : ∀ n x, |prodCoeffs T f n x| ≤ m) : f ≫ quotientMap = 0 :=
  finite_range_zero f (Finset.Icc (-m) m) fun n x => Finset.mem_Icc.mpr (abs_le.mp (h n x))

lemma eta_zero : eta ≫ quotientMap = 0 := by
  apply (cancel_epi (cokernel.π base)).mp
  rw [← Category.assoc, eta_π, comp_zero]
  apply bounded_zero _ 1
  intro n x
  rw [etaLift_coeffs, coordDelta_apply]
  split <;> simp

def boundedDirac : P ⟶ Bdd := kernel.lift quotientMap eta eta_zero

@[reassoc]
lemma boundedDirac_incl : boundedDirac ≫ incl = eta := kernel.lift_ι _ _ _

instance dirac_mono : Mono boundedDirac := mono_of_mono_fac boundedDirac_incl

abbrev SmallQuot := cokernel boundedDirac
abbrev toSmall := cokernel.π boundedDirac

end CondensedAnalytic.LiquidTheory.Dirac
