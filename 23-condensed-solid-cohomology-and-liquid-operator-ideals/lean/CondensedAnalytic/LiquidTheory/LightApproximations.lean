import CondensedAnalytic.LiquidTheory.LightExt
import Mathlib.Topology.Category.LightProfinite.AsLimit

/-! Continuous finite approximations of a light profinite space.
The first approximation is constant, and the value at infinity is
the identity. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory LiquidNullSequence Filter
open DerivedCondensed.Light
open scoped Topology
namespace CondensedAnalytic.LiquidTheory.Generator
local notation "S" => LiquidNullSequence.Seq
variable {T U : LightProfinite.{0}}

lemma component_finite (T : LightProfinite.{0}) (n : ℕ) : Finite (T.component n) :=
  inferInstanceAs (Finite (FintypeCat.toLightProfinite.obj _))

attribute [local instance] component_finite

def chooseLift (T : LightProfinite.{0}) (n : ℕ) : T.component n → T :=
  Function.surjInv (T.proj_surjective n)

lemma lift_eq (T : LightProfinite.{0}) (n : ℕ) (y : T.component n) :
    T.proj n (chooseLift T n y) = y := Function.surjInv_eq _ _

def readAll (T : LightProfinite.{0}) (x : T) : ∀ n, T.component n := fun n => T.proj n x

lemma embedding (T : LightProfinite.{0}) : Topology.IsEmbedding (readAll T) := by
  have hc : Continuous (readAll T) := continuous_pi fun n => (ConcreteCategory.hom (T.proj n)).continuous
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro x y he
  let f : Point ⟶ T := CompHausLike.ofHom _ ⟨fun _ => x,continuous_const⟩
  let g : Point ⟶ T := CompHausLike.ofHom _ ⟨fun _ => y,continuous_const⟩
  have hf : f = g := by
    apply T.asLimit.hom_ext
    intro i
    exact ConcreteCategory.hom_ext _ _ fun _ => congrFun he i.unop
  exact ConcreteCategory.congr_hom hf PUnit.unit

variable (t : T)

def approxAt : S → T → T
  | OnePoint.infty => id
  | OnePoint.some 0 => fun _ => t
  | OnePoint.some (n+1) => fun x => chooseLift T n (T.proj n x)

lemma approx_nat (n : ℕ) : Continuous (approxAt t (OnePoint.some n)) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    have : DiscreteTopology (T.component n) := Finite.instDiscreteTopology
    exact (continuous_of_discreteTopology (f := chooseLift T n)).comp
      (ConcreteCategory.hom (T.proj n)).continuous

lemma approx_read {n k : ℕ} (h : k < n) (x : T) :
    T.proj k (approxAt t (OnePoint.some n) x) = T.proj k x := by
  cases n with
  | zero => omega
  | succ n =>
    have hkn := Nat.le_of_lt_succ h
    have he (v : T) := congrFun (T.proj_comp_transitionMapLE' hkn) v
    rw [← he,← he x]
    change T.transitionMapLE hkn (T.proj n (chooseLift T n (T.proj n x))) =
      T.transitionMapLE hkn (T.proj n x)
    rw [lift_eq]

lemma approx_cont : Continuous (fun z : S × T => approxAt t z.1 z.2) := by
  apply (embedding T).continuous_iff.mpr
  apply continuous_pi
  intro k
  change Continuous (fun z : S × T => T.proj k (approxAt t z.1 z.2))
  rw [continuous_iff_continuousAt]
  rintro ⟨s,x⟩
  induction s using OnePoint.rec with
  | infty =>
    refine (((ConcreteCategory.hom (T.proj k)).continuous.comp continuous_snd).continuousAt
      (x := (OnePoint.infty,x))).congr ?_
    have ho : IsOpen (OnePoint.some '' Set.Iic k : Set S)ᶜ :=
      ((Set.finite_le_nat k).image OnePoint.some).isClosed.isOpen_compl
    have hm : (OnePoint.infty : S) ∈ (OnePoint.some '' Set.Iic k : Set S)ᶜ :=
      OnePoint.infty_notMem_image_coe
    filter_upwards [((ho.preimage continuous_fst).mem_nhds (show (OnePoint.infty,x) ∈
      Prod.fst ⁻¹' (OnePoint.some '' Set.Iic k : Set S)ᶜ from hm))] with z hz
    rcases z with ⟨s,y⟩
    induction s using OnePoint.rec with
    | infty => rfl
    | coe n =>
      have hn : k < n := lt_of_not_ge fun h => hz ⟨n,h,rfl⟩
      exact (approx_read t hn y).symm
  | coe n =>
    refine (((ConcreteCategory.hom (T.proj k)).continuous.comp ((approx_nat t n).comp
      continuous_snd)).continuousAt (x := (OnePoint.some n,x))).congr ?_
    have ho : IsOpen ({OnePoint.some n} : Set S) := by
      rw [← Set.image_singleton]
      exact OnePoint.isOpenMap_coe _ (isOpen_discrete _)
    filter_upwards [(ho.preimage continuous_fst).mem_nhds (show (OnePoint.some n,x) ∈
      Prod.fst ⁻¹' ({OnePoint.some n} : Set S) from rfl)] with y hy
    change y.1 = OnePoint.some n at hy
    change T.proj k (approxAt t (OnePoint.some n) y.2) = T.proj k (approxAt t y.1 y.2)
    rw [hy]

def approxMap : S ⊗ T ⟶ T :=
  CompHausLike.ofHom _ ⟨fun z => approxAt t z.1 z.2, approx_cont t⟩

end CondensedAnalytic.LiquidTheory.Generator
