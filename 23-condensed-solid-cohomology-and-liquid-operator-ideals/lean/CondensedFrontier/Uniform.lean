import CondensedFrontier.DiscreteNull

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

open MonoidalClosed
local notation "S" => LiquidNullSequence.Seq
variable {p : ℕ} {T : LightProfinite.{0}} {B : Type} [AddCommGroup B]

lemma splice (a : ℕ → LocallyConstant T B) (hn : ∃ n, ∀ i ≥ n, ∀ t, a i t = 0) :
    ∃ f : LocallyConstant (S × T) B, (∀ t, f (OnePoint.infty,t) = 0) ∧
      ∀ i t, f (OnePoint.some i,t) = a i t := by
  obtain ⟨n,hn⟩ := hn
  let b (k : ℕ) : LocallyConstant T (Terms B) :=
    ∑ i ∈ Finset.range k, (a i).map (Finsupp.single i)
  refine ⟨jointTrace (b n),fun t => traceLC_inf _,fun i t => ?_⟩
  have hb (k : ℕ) : b k t i = if i < k then a i t else 0 := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      unfold b
      rw [Finset.sum_range_succ,LocallyConstant.add_apply,Finsupp.add_apply]
      change b k t i + Finsupp.single k (a k t) i = _
      rw [ih,Finsupp.single_apply]
      by_cases e : k = i
      · subst k; simp
      simp only [ite_eq_right e,add_zero,show i < k+1 ↔ i < k by omega]
  change evalTrace (b n t) (OnePoint.some i) = _
  rw [evalTrace_val,hb]
  split
  · rfl
  · exact (hn i (by omega) t).symm

def uniformNull (v : ℕ → (Fr T ⟶ Adic p)) : Prop :=
  ∀ n, ∃ N, ∀ i ≥ N, ∀ t, residues (w := fixedBase p) (v i) n t = 0

lemma uniform_tail (u : Fr T ⟶ nullObject (Adic p)) :
    uniformNull (fun i => u ≫ item _ i) := by
  intro n
  let d := reduction (fixedBase p) n
  let v := u ≫ (ihom P).map d
  obtain ⟨N,hN⟩ := zeroTail (readFamily (uncurry v)) (readFamily_infty _)
  refine ⟨N,fun i hi t => ?_⟩
  have h := hN i hi t
  rw [← read_discrete] at h
  unfold v at h
  rw [Category.assoc,item_natural,← Category.assoc] at h
  exact h
theorem uniform_iff (hp : 2 ≤ p) (v : ℕ → (Fr T ⟶ Adic p)) :
    uniformNull v ↔ ∃! u : Fr T ⟶ nullObject (Adic p), ∀ i, u ≫ item _ i = v i := by
  have hw : ∀ i, 2 ≤ fixedBase p i := fun _ => hp
  constructor
  · intro h
    choose a ha hb using fun n => splice (T := T) (fun i => residues (v i) n) (h n)
    have hc : Compatible (w := fixedBase p) (T := S ⊗ T) a := by
      rintro n ⟨s,t⟩
      induction s using OnePoint.rec with
      | infty => erw [ha,ha,map_zero]
      | coe i =>
        erw [hb,hb]
        exact residues_compatible (v i) n t
    obtain ⟨w,hw'⟩ := residues_surjective hw hc
    have hz : freeProfinite.map (point OnePoint.infty ▷ T) ≫ w = 0 := by
      apply reductions_separate hw
      intro n
      apply (readLC _).injective
      apply LocallyConstant.ext
      intro t
      rw [Category.assoc,readLC_pull,map_zero]
      change residues w n (OnePoint.infty,t.2) = 0
      rw [hw']
      exact ha n t.2
    let u := curry (sectionFactor T ⟨w,hz⟩)
    have hu (i : ℕ) : u ≫ item _ i = v i := by
      apply reduction_ext hw
      intro n
      apply (readLC _).injective
      apply LocallyConstant.ext
      intro t
      unfold u
      rw [read_item,uncurry_curry,projection_factor,Category.assoc]
      unfold FrMap
      rw [readLC_pull]
      change residues w n (OnePoint.some i,t) = residues (v i) n t
      rw [hw']
      exact hb n i t
    refine ⟨u,hu,fun y hy => ?_⟩
    have := integral_mono hp
    apply (cancel_mono (includeSeq (Adic p))).mp
    apply Pi.hom_ext
    intro i
    change (_ ≫ _) ≫ coord _ i = (_ ≫ _) ≫ coord _ i
    rw [Category.assoc,Category.assoc,includeSeq,assemble_coord,hy,hu]
  · rintro ⟨u,hu,_⟩
    rw [← funext hu]
    exact uniform_tail u

end CondensedFrontier
