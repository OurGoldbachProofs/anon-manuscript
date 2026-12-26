import CondensedCrown.EndDivisibility
import Mathlib.Algebra.Module.ZMod

/-! The column module modulo the first power of the prime. -/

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


abbrev Residual (p : ℕ) := Digit p 1
abbrev Vectors (p : ℕ) := ℕ →₀ Residual p

lemma residual_prime (p : ℕ) [Fact p.Prime] : Fact (place (fixedBase p) 1).Prime :=
  ⟨by rw [place_power,pow_one]; exact Fact.out⟩

variable [Fact p.Prime]

def column (p : ℕ) [Fact p.Prime] : matrices p →+ Vectors p :=
  AddMonoidHom.mk' (fun f =>
    Finsupp.ofSupportFinite (fun i => digit p 1 (cell (raw f) i 0))
      (row_support (fun i => cell (raw f) i 0)
        (col_finite (Fact.out : p.Prime).two_le f 0) 1)) (by
    intro f g
    apply Finsupp.ext
    intro i
    have e : cell (raw (f+g)) i 0 = cell (raw f) i 0 + cell (raw g) i 0 := by
      apply End.ext
      change single _ 0 ≫ (raw f + raw g) ≫ coord _ i = (_ ≫ _ ≫ _) + (_ ≫ _ ≫ _)
      rw [Preadditive.add_comp,Preadditive.comp_add]
    exact (congrArg (digit p 1) e).trans (map_add (digit p 1) _ _))

lemma column_eq (f : matrices p) (i : ℕ) :
    column p f i = digit p 1 (cell (raw f) i 0) := rfl

lemma column_onto (p : ℕ) [Fact p.Prime] : Function.Surjective (column p) := by
  intro x
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  let t (i j : ℕ) : Scalar p := if j = 0 ∧ i ∈ x.support then (a i : Scalar p) else 0
  have hr (i : ℕ) : rowDecay (t i) := by
    intro n
    refine ⟨1,fun j hj => ?_⟩
    rw [show t i j = 0 from ite_eq_right (by omega),map_zero]
  have hc (j : ℕ) : rowDecay (fun i => t i j) := by
    intro n
    refine ⟨x.support.sup id + 1,fun i hi => ?_⟩
    have hn : i ∉ x.support := by
      intro h
      have : i ≤ x.support.sup id := Finset.le_sup (f := id) h
      omega
    change digit p n (t i j) = 0
    rw [show t i j = 0 from ite_eq_right (fun h => hn h.2),map_zero]
  obtain ⟨f,hf⟩ := realize (Fact.out : p.Prime).two_le t hr hc
  refine ⟨f,Finsupp.ext (fun i => ?_)⟩
  rw [column_eq,hf]
  by_cases hi : i ∈ x.support
  · rw [show t i 0 = _ from ite_eq_left (And.intro rfl hi),map_intCast,ha]
  rw [show t i 0 = 0 from ite_eq_right (fun h => hi h.2),map_zero,Finsupp.notMem_support_iff.mp hi]

lemma column_zero (f g : matrices p) (h : column p g = 0) : column p (f * g) = 0 := by
  have hz (i : ℕ) : digit p 1 (cell (raw g) i 0) = 0 :=
    DFunLike.congr_fun h i
  choose y hy using fun i => digit_factor 1 (hz i)
  let v := assemble fun i => (y i).asHom
  have hv : single _ 0 ≫ raw g = p • v := by
    apply Pi.hom_ext
    intro i
    change (_ ≫ raw g) ≫ coord _ i = (p • v) ≫ coord _ i
    rw [Category.assoc,Preadditive.nsmul_comp,show v ≫ coord _ i = _ from
      assemble_coord (fun i => (y i).asHom) i]
    have he := hy i
    rw [pow_one,← nsmul_eq_mul] at he
    exact congrArg End.asHom he
  apply Finsupp.ext
  intro i
  have ht : cell (raw (f*g)) i 0 = (p : Scalar p)^1 * End.of (v ≫ raw f ≫ coord _ i) := by
    rw [pow_one,← nsmul_eq_mul]
    apply End.ext
    change single _ 0 ≫ (raw g ≫ raw f) ≫ coord _ i = p • (v ≫ raw f ≫ coord _ i)
    rw [Category.assoc,← Category.assoc,hv,Preadditive.nsmul_comp]
  rw [column_eq,ht]
  exact (digit_scale 1 0 _).mpr (digit_zero _)

lemma column_congr (f : matrices p) {g k : matrices p} (h : column p g = column p k) :
    column p (f*g) = column p (f*k) := by
  have z := column_zero f (g-k) (by rw [map_sub,h,sub_self])
  rw [mul_sub,map_sub] at z
  exact sub_eq_zero.mp z

end CondensedCrown.Corona
