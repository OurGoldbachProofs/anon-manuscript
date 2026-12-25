import CondensedAnalytic.LiquidTheory.ConeInverse
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! A universal property for the first leg of a sequential telescope
under extension and uniqueness into each specified target. -/
noncomputable section
open CategoryTheory Limits Pretriangulated
namespace CondensedAnalytic.LiquidTheory.Telescope

variable {C : Type*} [Category* C] [HasCoproductsOfShape ℕ C]
  {X : ℕ → C} (f : ∀ i, X i ⟶ X (i+1))

def jump : (∐ X) ⟶ (∐ X) := Sigma.desc fun i => f i ≫ Sigma.ι X (i+1)

@[reassoc]
lemma incl_jump (i : ℕ) :
    Sigma.ι X i ≫ jump f = f i ≫ Sigma.ι X (i+1) := Sigma.ι_comp_desc _ _

variable [Preadditive C]

def boundary : (∐ X) ⟶ (∐ X) := 𝟙 _ - jump f

lemma incl_boundary (i : ℕ) :
    Sigma.ι X i ≫ boundary f = Sigma.ι X i - f i ≫ Sigma.ι X (i+1) := by
  rw [boundary, Preadditive.comp_sub, Category.comp_id, incl_jump]

variable {M : C}

def extend (h : ∀ i, Function.Bijective (fun g : X (i+1) ⟶ M => f i ≫ g))
    (a : X 0 ⟶ M) (b : (∐ X) ⟶ M) : ∀ i, X i ⟶ M
  | 0 => a
  | i+1 => ((h i).surjective (extend h a b i - Sigma.ι X i ≫ b)).choose

lemma extend_succ (h : ∀ i, Function.Bijective (fun g : X (i+1) ⟶ M => f i ≫ g))
    (a : X 0 ⟶ M) (b : (∐ X) ⟶ M) (i : ℕ) :
    f i ≫ extend f h a b (i+1) = extend f h a b i - Sigma.ι X i ≫ b :=
  ((h i).surjective (extend f h a b i - Sigma.ι X i ≫ b)).choose_spec

theorem boundary_solve (h : ∀ i, Function.Bijective (fun g : X (i+1) ⟶ M => f i ≫ g))
    (a : X 0 ⟶ M) (b : (∐ X) ⟶ M) :
    ∃ u : (∐ X) ⟶ M, boundary f ≫ u = b ∧ Sigma.ι X 0 ≫ u = a := by
  refine ⟨Sigma.desc (extend f h a b), ?_, Sigma.ι_comp_desc _ _⟩
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, incl_boundary, Preadditive.sub_comp, Sigma.ι_comp_desc, Category.assoc,
    Sigma.ι_comp_desc, extend_succ, sub_sub_cancel]

lemma boundary_unique (h : ∀ i, Function.Bijective (fun g : X (i+1) ⟶ M => f i ≫ g))
    (u : (∐ X) ⟶ M) (hu : boundary f ≫ u = 0) (hz : Sigma.ι X 0 ≫ u = 0) :
    u = 0 := by
  apply Sigma.hom_ext
  intro i
  rw [comp_zero]
  induction i with
  | zero => exact hz
  | succ i ih =>
    apply (h i).injective
    have hc : Sigma.ι X i ≫ boundary f ≫ u = 0 := by rw [hu, comp_zero]
    rw [← Category.assoc, incl_boundary, Preadditive.sub_comp, ih, zero_sub, neg_eq_zero,
      Category.assoc] at hc
    exact hc.trans (comp_zero.symm)

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {P : ObjectProperty C} [P.IsStableUnderShift ℤ]

theorem telescope_map (h : ∀ i, P.isLocal (f i)) {Z : C}
    {g : (∐ X) ⟶ Z} {d : Z ⟶ (∐ X)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (boundary f) g d ∈ distTriang _) :
    P.isLocal (Sigma.ι X 0 ≫ g) := by
  intro M hm
  have h' := fun i => h i M hm
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    refine cancel_leg _ ht (P := P) ?_ hm (a-b) ?_
    · intro N hn w
      obtain ⟨u,hu,_⟩ := boundary_solve f (fun i => h i N hn) 0 w
      exact ⟨u,hu⟩
    · change g ≫ (a-b) = 0
      refine boundary_unique f h' _ ?_ ?_
      · have h₀ : boundary f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ ht
        rw [← Category.assoc, h₀, zero_comp]
      · rw [← Category.assoc, Preadditive.comp_sub]
        exact sub_eq_zero.mpr hab
  · intro a
    obtain ⟨u,hu,ha⟩ := boundary_solve f h' a 0
    obtain ⟨v,hv⟩ := Triangle.yoneda_exact₂ _ ht u hu
    change u = g ≫ v at hv
    exact ⟨v,(Category.assoc _ _ _).trans ((congrArg (Sigma.ι X 0 ≫ ·) hv.symm).trans ha)⟩

end CondensedAnalytic.LiquidTheory.Telescope
