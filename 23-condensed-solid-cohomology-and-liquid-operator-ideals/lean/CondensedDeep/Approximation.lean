import CondensedAnalytic.LiquidTheory.LightApproximations

/-! Collapse the terminal fiber of a sequence of finite quotients.
The resulting convergent sequence is a quotient map. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory LiquidNullSequence Filter
open DerivedCondensed.Light
open scoped Topology
open CondensedAnalytic.LiquidTheory CondensedAnalytic.LiquidTheory.Generator
namespace CondensedDeep.Approximation
local notation "S" => LiquidNullSequence.Seq
variable {T U : LightProfinite.{0}}

attribute [local instance] component_finite

abbrev Labels (T : LightProfinite.{0}) := Σ n, T.component n

variable (t : T)

include t in
lemma labels_infinite : Infinite (Labels T) :=
  Infinite.of_injective (fun n : ℕ => (⟨n,T.proj n t⟩ : Labels T)) fun _ _ h =>
    congrArg Sigma.fst h

def address : Labels T ≃ ℕ :=
  have := labels_infinite t
  enumerate (Labels T)

def label (n : ℕ) (x : T) := address t ⟨n,T.proj n x⟩

lemma label_cont (n : ℕ) : Continuous (label t n) := by
  have : DiscreteTopology (T.component n) := Finite.instDiscreteTopology
  exact (continuous_of_discreteTopology (f := fun y => address t ⟨n,y⟩)).comp
    (ConcreteCategory.hom (T.proj n)).continuous

lemma escapes (b : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ x, b ≤ label t n x := by
  let a := fun j => ((address t).symm j).1
  refine ⟨(Finset.range b).sup a + 1,fun n hn x => le_of_not_gt fun he => ?_⟩
  have h := Finset.le_sup (f := a) (Finset.mem_range.mpr he)
  have ha : a (label t n x) = n := by unfold label a; rw [Equiv.symm_apply_apply]
  rw [ha] at h
  omega

def encode : S ⊗ T ⟶ S :=
  CompHausLike.ofHom _ ⟨seqFun (fun n x => OnePoint.some (label t n x)) OnePoint.infty, by
    apply continuous_seqFun_infty
    · exact fun n => OnePoint.continuous_coe.comp (label_cont t n)
    intro b
    obtain ⟨N,hN⟩ := escapes t b
    exact ⟨N,fun n hn x k he => (OnePoint.coe_injective he) ▸ hN n hn x⟩⟩

theorem encode_surjective : Function.Surjective (encode t) := by
  intro u
  induction u using OnePoint.rec with
  | infty => exact ⟨(OnePoint.infty,t),rfl⟩
  | coe i =>
    obtain ⟨⟨n,y⟩,rfl⟩ := (address t).surjective i
    obtain ⟨x,hx⟩ := T.proj_surjective n y
    exact ⟨(OnePoint.some n,x),by subst y; rfl⟩

lemma same_level (n : ℕ) {x y : T} (h : T.proj n x = T.proj n y) :
    approxAt t (OnePoint.some n) x = approxAt t (OnePoint.some n) y ∧
    approxAt t (OnePoint.some (n+1)) x = approxAt t (OnePoint.some (n+1)) y := by
  refine ⟨?_,congrArg (chooseLift T n) h⟩
  cases n with
  | zero => rfl
  | succ n =>
    have he : T.proj n x = T.proj n y := by
      rw [← T.proj_comp_transitionMap' n, Function.comp_apply, Function.comp_apply,h]
    exact congrArg (chooseLift T n) he

def later : S ⊗ T ⟶ T := step ▷ T ≫ approxMap t

lemma pair_rel (x y : ↥(S ⊗ T)) (h : encode t x = encode t y) :
    (approxMap t x = approxMap t y ∧ later t x = later t y) ∨
    (approxMap t x = later t x ∧ approxMap t y = later t y) := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  induction i using OnePoint.rec with
  | infty =>
    induction j using OnePoint.rec with
    | infty => exact .inr ⟨rfl,rfl⟩
    | coe j => exact False.elim (OnePoint.infty_ne_coe (label t j y) h)
  | coe i =>
    induction j using OnePoint.rec with
    | infty => exact False.elim (OnePoint.coe_ne_infty (label t i x) h)
    | coe j =>
      have he : label t i x = label t j y := OnePoint.coe_injective h
      have hs : (⟨i,T.proj i x⟩ : Labels T) = ⟨j,T.proj j y⟩ := (address t).injective he
      obtain rfl : i = j := congrArg Sigma.fst hs
      exact .inl (same_level t i (eq_of_heq (Sigma.mk.inj hs).2))

open Preadditive

def increment := FrMap (later t) - FrMap (approxMap t)

lemma increment_descend :
    ∃ v : Fr S ⟶ Fr T, FrMap (encode t) ≫ v = increment t := by
  apply ExistsUnique.exists
  apply free_descend _ (encode_surjective t)
  intro U a b he
  let r := approxMap t
  let s := later t
  let A : Set U := {x | r (a x) = r (b x) ∧ s (a x) = s (b x)}
  let B : Set U := {x | r (a x) = s (a x) ∧ r (b x) = s (b x)}
  have hr (i : U ⟶ S ⊗ T) : Continuous (fun x => r (i x)) :=
    (ConcreteCategory.hom r).continuous.comp (ConcreteCategory.hom i).continuous
  have hs (i : U ⟶ S ⊗ T) : Continuous (fun x => s (i x)) :=
    (ConcreteCategory.hom s).continuous.comp (ConcreteCategory.hom i).continuous
  refine free_closed_cover A B
    ((isClosed_eq (hr a) (hr b)).inter (isClosed_eq (hs a) (hs b)))
    ((isClosed_eq (hr a) (hs a)).inter (isClosed_eq (hr b) (hs b)))
    (fun x => pair_rel t _ _ (ConcreteCategory.congr_hom he x)) ?_ ?_
  · intro V i hi
    have hf : i ≫ a ≫ approxMap t = i ≫ b ≫ approxMap t :=
      ConcreteCategory.hom_ext _ _ fun x => (hi x).1
    have hg : i ≫ a ≫ later t = i ≫ b ≫ later t :=
      ConcreteCategory.hom_ext _ _ fun x => (hi x).2
    simp only [increment,FrMap,comp_sub,← Functor.map_comp,hf,hg]
  · intro V i hi
    have hf : i ≫ a ≫ approxMap t = i ≫ a ≫ later t :=
      ConcreteCategory.hom_ext _ _ fun x => (hi x).1
    have hg : i ≫ b ≫ approxMap t = i ≫ b ≫ later t :=
      ConcreteCategory.hom_ext _ _ fun x => (hi x).2
    simp only [increment,FrMap,comp_sub,← Functor.map_comp,hf,hg,sub_self]

def second (T : LightProfinite.{0}) : S ⊗ T ⟶ T :=
  CompHausLike.ofHom _ ⟨Prod.snd,continuous_snd⟩

def path : NullSection T (Fr T) :=
  ⟨FrMap (second T) - FrMap (approxMap t),by
    unfold FrMap
    rw [comp_sub,← Functor.map_comp,← Functor.map_comp]
    exact sub_eq_zero.mpr rfl⟩

lemma path_diff : (deltaSection T (path t)).val = increment t := by
  change FrMap (second T) - FrMap (approxMap t) -
    FrMap (step ▷ T) ≫ (FrMap (second T) - FrMap (approxMap t)) = _
  have he : step ▷ T ≫ second T = second T := rfl
  rw [increment, later, comp_sub]
  unfold FrMap
  rw [← Functor.map_comp, ← Functor.map_comp, he]
  abel

end CondensedDeep.Approximation
