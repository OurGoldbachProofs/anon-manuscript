import CondensedZenith.EndComplete
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedApex.Division CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Endomorphism
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

open Finset CondensedAnalytic.LiquidTheory

/-- Null sequences commute with arbitrary products by adjunction. -/
lemma product_null (X Y : A) :
    Function.Bijective (fun f : X ⟶ cZero (productSpace Y) =>
      fun j => f ≫ Null.map (coord Y j)) := by
  let a := ihom.adjunction (nullSeqQuotientMod ℤ)
  let e := a.homEquiv X (productSpace Y)
  let b := Equiv.piCongrRight fun _ : ℕ => a.homEquiv X Y
  apply bij_square _ _ e b _ (projections _ Y).bijective
  intro u
  funext j
  exact a.homEquiv_naturality_right u (coord Y j)

def erase (y : Points (cZero (series p))) (i : ℕ) : Points (cZero (series p)) :=
  ∑ j ∈ range i, y ≫ Null.map (coord (Adic p) j) ≫ Null.map (single (Adic p) j)

lemma erase_mod (hp : 2 ≤ p) (y : Points (cZero (series p))) (i : ℕ) :
    erase y i ≫ Null.map (ontoQ p) = 0 := by
  unfold erase
  rw [Preadditive.sum_comp]
  apply sum_eq_zero
  intro j _
  rw [Category.assoc,Category.assoc,← Null.map_comp,single_killed hp,
    Null.map_zero,comp_zero,comp_zero]

lemma erase_entry (y : Points (cZero (series p))) (i j : ℕ) :
    erase y i ≫ Null.map (coord (Adic p) j) =
      if j < i then y ≫ Null.map (coord (Adic p) j) else 0 := by
  rw [erase,Preadditive.sum_comp]
  simp only [Category.assoc,← Null.map_comp,single_coord]
  by_cases h : j < i
  · rw [sum_eq_single_of_mem j (mem_range.mpr h),ite_eq_left h]
    · simp
    intro k _ hk
    simp [hk]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro k hk
  have hn : k ≠ j := (mem_range.mp hk).trans_le (not_lt.mp h) |>.ne
  simp [hn]

def corner (x : ℕ → Points X) (j : ℕ) : ProdZ ⟶ X :=
  ∑ i ∈ range (j+1), coord Z i ≫ atUnit.inv ≫ x i

lemma corner_entry (x : ℕ → Points X) (i j : ℕ) :
    dirac i ≫ corner x j = if i ≤ j then x i else 0 := by
  rw [← dirac_single,corner,Category.assoc,Preadditive.comp_sum]
  simp only [← Category.assoc (single _ _) (coord _ _),single_coord]
  by_cases h : i ≤ j
  · rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le h)),ite_eq_left h]
    · simp
    intro k _ hk
    simp [Ne.symm hk]
  rw [ite_eq_right h,sum_eq_zero,comp_zero]
  intro k hk
  have hn : i ≠ k := by have := mem_range.mp hk; omega
  simp [hn]

/-- For each output coordinate use only the finite initial segment of the inputs.
On every input generator the discarded part is finite in the output index. -/
theorem triangular (hp : 2 ≤ p) (x : ℕ → Points (cZero (corona p))) :
    ∃ g : ProdZ ⟶ cZero (corona p), ∀ i, dirac i ≫ g = x i := by
  have := point_projective
  have : Epi (Null.map (ontoQ p)) := ((short_quotient (integral_mono hp)).map_of_exact Null).epi_g
  let y (i : ℕ) := Projective.factorThru (x i) (Null.map (ontoQ p))
  let z (j i : ℕ) := y i ≫ Null.map (coord (Adic p) j)
  obtain ⟨g,hg⟩ := (product_null ProdZ (Adic p)).2 (fun j => corner (z j) j)
  refine ⟨g ≫ Null.map (ontoQ p),fun i => ?_⟩
  have he : dirac i ≫ g + erase (y i) i = y i := by
    apply (product_null _ (Adic p)).1
    funext j
    change (_ + _) ≫ Null.map _ = _
    rw [Preadditive.add_comp,Category.assoc,show g ≫ Null.map (coord _ j) = _ from
      congrFun hg j,corner_entry,erase_entry]
    change (if i ≤ j then z j i else 0) + (if j < i then z j i else 0) = z j i
    by_cases h : i ≤ j
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
    rw [ite_eq_right h,ite_eq_left (not_le.mp h),zero_add]
  have h := congrArg (· ≫ Null.map (ontoQ p)) he
  rw [Preadditive.add_comp,erase_mod hp,add_zero,Category.assoc] at h
  exact h.trans (Projective.factorThru_comp _ _)

theorem extend_null (hp : 2 ≤ p) (f : integral p ⟶ cZero (corona p)) :
    ∃ g : series p ⟶ cZero (corona p), embedding p ≫ g = f := by
  have hc := null_complete (quotient_complete hp)
  obtain ⟨u,hu⟩ := triangular hp (fun i => unitAt p i ≫ f)
  obtain ⟨g,hg⟩ := (on_series hp hc).2 u
  refine ⟨g,(dense hp hc).1 ?_⟩
  funext i
  change (basis i ≫ generators p) ≫ includeSeq (Adic p) ≫ g = unitAt p i ≫ f
  erw [← Category.assoc,include_basis_eq,Category.assoc,show powerFunctor.map _ ≫ g = u from hg]
  exact hu i

end CondensedZenith.Endomorphism
