import CondensedCrown.EndDiagonal

/-! Every matrix null separately in its rows and columns represents a morphism. -/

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


def rowDecay (x : ℕ → Scalar p) : Prop :=
  ∀ n, ∃ N, ∀ j ≥ N, digit p n (x j) = 0

lemma row_support (x : ℕ → Scalar p) (hx : rowDecay x) (n : ℕ) :
    (Function.support (fun i => digit p n (x i))).Finite := by
  obtain ⟨N,hN⟩ := hx n
  apply (Set.finite_Iio N).subset
  intro j hj
  exact lt_of_not_ge (fun h => hj (hN j h))

lemma realize_row (hp : 2 ≤ p) (x : ℕ → Scalar p) (hx : rowDecay x) :
    ∃ f : series p ⟶ Adic p, ∀ j, single _ j ≫ f = (x j).asHom := by
  let r : Rows (fixedBase p) := fun n => Finsupp.ofSupportFinite _ (row_support x hx n)
  have hr : coherent r := by
    intro i j
    change transition _ _ (digit p (i+1) (x j)) = digit p i (x j)
    rw [digit_spec,digit_spec]
    exact residues_compatible _ _ _
  obtain ⟨g,hg⟩ := rows_surjective (w := fixedBase p) (fun _ => hp) r hr
  obtain ⟨f,hf⟩ := (on_series hp (CondensedApex.Division.adic_complete hp)).2 g
  refine ⟨f,fun j => ?_⟩
  apply reduction_ext (w := fixedBase p) (fun _ => hp)
  intro n
  apply initial_injective (p := p)
  have e : rows (fromIntegers p ≫ f) n j = digit p n (x j) := by
    rw [show fromIntegers p ≫ f = g from hf,hg]
    rfl
  rw [rows,coeff_dirac,← Category.assoc,← Category.assoc,from_basis,Category.assoc] at e
  rw [← testOne_eval _ n PUnit.unit,at_one]
  exact e

theorem realize (hp : 2 ≤ p) (x : ℕ → ℕ → Scalar p)
    (hr : ∀ i, rowDecay (x i)) (hc : ∀ j, rowDecay (fun i => x i j)) :
    ∃ f : matrices p, ∀ i j, cell (raw f) i j = x i j := by
  choose u hu using fun i => realize_row hp (x i) (hr i)
  let g := assemble u
  have hg (i j : ℕ) : cell g i j = x i j := by
    apply End.ext
    change single _ j ≫ assemble u ≫ coord _ i = _
    rw [assemble_coord,hu]
  have h : columns g := by
    intro j n
    simp only [hg]
    exact hc j n
  exact ⟨matrixOf hp g h,hg⟩

end CondensedCrown.Corona
