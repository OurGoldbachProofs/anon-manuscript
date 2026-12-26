import CondensedCrown.EndDigits

/-! Matrix coordinates from the actual maps between products. -/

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


abbrev Operator (p : ℕ) := series p ⟶ series p

def cell (f : Operator p) (i j : ℕ) : Scalar p :=
  End.of (single (Adic p) j ≫ f ≫ coord (Adic p) i)

def raw (f : matrices p) : Operator p := f.val.asHom

lemma cell_sub (f g : Operator p) (i j : ℕ) :
    cell (f-g) i j = cell f i j - cell g i j := by
  apply End.ext
  change single _ _ ≫ (f-g) ≫ _ = (_ ≫ f ≫ _) - (_ ≫ g ≫ _)
  rw [Preadditive.sub_comp,Preadditive.comp_sub]

def fromIntegers (p : ℕ) : ProdZ ⟶ series p := powerFunctor.map (diagonal (fixedBase p))

lemma from_basis (p j : ℕ) : dirac j ≫ fromIntegers p = pointOne p ≫ single (Adic p) j := by
  rw [fromIntegers,← dirac_single,Category.assoc,single_power,← Category.assoc]
  rfl

lemma generator_grid (p j : ℕ) :
    (basis j ≫ generators p) ≫ embedding p = pointOne p ≫ single (Adic p) j :=
  (include_basis_eq p j).trans (from_basis p j)

lemma row_formula (f : Operator p) (i j n : ℕ) :
    rows (w := fixedBase p) (fromIntegers p ≫ f ≫ coord _ i) n j = digit p n (cell f i j) := by
  rw [digit_spec,rows,coeff_dirac,← Category.assoc,← Category.assoc,from_basis]
  simp only [Category.assoc]
  rfl

theorem row_finite (f : Operator p) (i n : ℕ) :
    ∃ N, ∀ j ≥ N, digit p n (cell f i j) = 0 := by
  let x := rows (w := fixedBase p) (fromIntegers p ≫ f ≫ coord _ i) n
  refine ⟨x.support.sup id + 1,fun j hj => ?_⟩
  rw [← row_formula]
  by_contra h
  have hm : j ∈ x.support := Finsupp.mem_support_iff.mpr h
  have : j ≤ x.support.sup id := Finset.le_sup (f := id) hm
  omega

lemma row_ext (hp : 2 ≤ p) {f g : Operator p} (i : ℕ)
    (h : ∀ j, cell f i j = cell g i j) : f ≫ coord _ i = g ≫ coord _ i := by
  apply (on_series hp (CondensedApex.Division.adic_complete hp)).1
  apply rows_ext (w := fixedBase p) (fun _ => hp)
  intro n j
  exact (row_formula f i j n).trans ((congrArg (digit p n) (h j)).trans (row_formula g i j n).symm)

theorem matrix_ext (hp : 2 ≤ p) {f g : Operator p} (h : ∀ i j, cell f i j = cell g i j) :
    f = g := by
  apply Pi.hom_ext
  intro i
  exact row_ext hp i (h i)

def decays (f : Operator p) : Prop :=
  ∀ n, ∃ N, ∀ i ≥ N, ∀ j, digit p n (cell f i j) = 0

lemma row_zero (hp : 2 ≤ p) {f : Operator p} (i n : ℕ)
    (h : ∀ j, digit p n (cell f i j) = 0) :
    f ≫ coord (Adic p) i ≫ reduction (fixedBase p) n = 0 := by
  let g := f ≫ coord (Adic p) i ≫ reduction (fixedBase p) n
  have z : fromIntegers p ≫ g = 0 := by
    apply coeff_injective
    apply Finsupp.ext
    intro j
    rw [map_zero]
    dsimp only [g]
    rw [← Category.assoc f,← Category.assoc]
    exact (row_formula f i j n).trans (h j)
  let s := (diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact powerFunctor
  have := s.epi_g
  change g = 0
  rw [← s.exact.g_desc g z,circle_power_hom (fixedBase p) (s.exact.desc g z),comp_zero]

end CondensedCrown.Corona
