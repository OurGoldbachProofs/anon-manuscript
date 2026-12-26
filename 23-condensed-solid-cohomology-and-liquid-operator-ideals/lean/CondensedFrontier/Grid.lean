import CondensedFrontier.NullRange
import CondensedFrontier.Quotient

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

attribute [local instance] copies_limits copies_colimits power_add
variable {X Y : A} {p : ℕ} {B : Type} [AddCommGroup B]

lemma single_power (g : X ⟶ Y) (i : ℕ) :
    single X i ≫ powerFunctor.map g = g ≫ single Y i := by
  apply Pi.hom_ext
  intro j
  change _ ≫ coord _ j = _ ≫ coord _ j
  rw [Category.assoc,Category.assoc,power_coord,← Category.assoc,single_coord,single_coord]
  split <;> simp

def grid : ProdZ ⟶ productSpace ProdZ :=
  assemble fun i => assemble fun j => prodπ (Nat.pair i j)

lemma grid_epi : Epi grid := by
  let g : productSpace ProdZ ⟶ ProdZ :=
    assemble fun n => coord ProdZ n.unpair.1 ≫ prodπ n.unpair.2
  have h : g ≫ grid = 𝟙 _ := by
    apply Pi.hom_ext
    intro i
    apply Pi.hom_ext
    intro j
    change ((_ ≫ _) ≫ coord ProdZ i) ≫ coord Z j = (𝟙 _ ≫ coord ProdZ i) ≫ coord Z j
    rw [Category.id_comp,Category.assoc g,grid,assemble_coord,Category.assoc,assemble_coord]
    unfold g
    erw [assemble_coord,Nat.unpair_pair]
  exact epi_of_epi_fac h

lemma grid_dirac (i j : ℕ) : dirac (Nat.pair i j) ≫ grid = dirac j ≫ single ProdZ i := by
  apply Pi.hom_ext
  intro a
  apply Pi.hom_ext
  intro b
  change (_ ≫ coord ProdZ a) ≫ coord Z b = (_ ≫ coord ProdZ a) ≫ coord Z b
  rw [Category.assoc (dirac _),grid,assemble_coord,Category.assoc,assemble_coord,
    Category.assoc _ (single _ _),single_coord]
  by_cases h : i = a
  · subst a
    rw [ite_eq_left rfl,Category.comp_id]
    apply (unitCoeffs Point).injective
    apply LocallyConstant.ext
    intro t
    change unitCoeffs _ (dirac _ ≫ prodπ _) _ = unitCoeffs _ (dirac _ ≫ prodπ _) _
    rw [dirac_proj,dirac_proj]
    simp only [Nat.pair_eq_pair,true_and]
  · rw [ite_eq_right h,comp_zero,zero_comp]
    apply (unitCoeffs Point).injective
    apply LocallyConstant.ext
    intro t
    rw [dirac_proj,ite_eq_right (fun e => h (Nat.pair_eq_pair.mp e).1),map_zero (unitCoeffs Point)]
    rfl

lemma by_dirac (g : ProdZ ⟶ disc B) (hg : ∀ i, dirac i ≫ g = 0) : g = 0 := by
  apply coeff_injective
  apply Finsupp.ext
  intro i
  rw [coeff_dirac,coeff_dirac,hg,comp_zero]
theorem circle_power_hom (w : ℕ → ℕ) (g : productSpace (Circle w) ⟶ disc B) : g = 0 := by
  have := grid_epi
  have he : Epi (powerFunctor.map (cokernel.π (tower w))) := inferInstance
  apply (cancel_epi (powerFunctor.map (cokernel.π (tower w)))).mp
  apply (cancel_epi grid).mp
  rw [comp_zero,comp_zero]
  apply by_dirac
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
  rw [← Category.assoc,grid_dirac,Category.assoc,← Category.assoc (single _ _),
    single_power,Category.assoc,(hom_circle_zero w B).elim (single _ _ ≫ g) 0,comp_zero,comp_zero]

theorem discrete_restriction (hp : 2 ≤ p) (g : series p ⟶ disc B)
    (hg : includeSeq (Adic p) ≫ g = 0) : g = 0 := by
  have hs := (diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact powerFunctor
  have hz : powerFunctor.map (diagonal (fixedBase p)) ≫ g = 0 := by
    apply by_dirac
    intro i
    rw [← Category.assoc,← include_basis_eq]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans comp_zero)
  have := hs.epi_g
  rw [← hs.exact.g_desc g hz,circle_power_hom (fixedBase p) (hs.exact.desc g hz),comp_zero]

end CondensedFrontier
