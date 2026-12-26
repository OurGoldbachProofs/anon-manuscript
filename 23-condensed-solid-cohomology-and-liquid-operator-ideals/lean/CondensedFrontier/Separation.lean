import CondensedFrontier.Corona
import CondensedFrontier.Grid
import CondensedDeepExt.CrtDiagonal

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ} {B : Type} [AddCommGroup B]

theorem corona_discrete (hp : 2 ≤ p) : Subsingleton (corona p ⟶ disc B) :=
  quotient_hom _ (discrete_restriction hp)

def pointOne (p : ℕ) : Points (Adic p) := onePointArrow ≫ diagonal (fixedBase p)

lemma first_residue (hp : 2 ≤ p) :
    residues (pointOne p) 1 PUnit.unit ≠ 0 := by
  rw [pointOne,Crt.diagonal_residues,onePointArrow,dirac_proj,ite_eq_left rfl,Int.cast_one]
  have ht : 1 < place (fixedBase p) 1 := by
    rw [place,place,Nat.mul_one]
    exact hp
  let : Fact (1 < place (fixedBase p) 1) := ⟨ht⟩
  exact one_ne_zero

theorem constant_survives (hp : 2 ≤ p) : pointQuot p (fun _ => pointOne p) ≠ 0 := by
  rw [Ne,pointQuot_zero hp,points_null (completion_solid (w := fixedBase p) (fun _ => hp))]
  rintro ⟨g,hg⟩
  let r := rows (w := fixedBase p) g 1
  obtain ⟨i,hi⟩ := Set.infinite_univ (α := ℕ) |>.exists_notMem_finset r.support
  have hz : r i = 0 := Finsupp.notMem_support_iff.mp hi.2
  apply first_residue hp
  unfold r rows at hz
  rw [coeff_dirac,← Category.assoc,hg] at hz
  exact hz

theorem corona_nonzero (hp : 2 ≤ p) : Nontrivial (Ext.{0} (corona p) (Adic p) 1) := by
  let : Nontrivial (Points (corona p)) := ⟨⟨_,_,constant_survives hp⟩⟩
  exact (corona_ext hp).symm.injective.nontrivial

end CondensedFrontier
