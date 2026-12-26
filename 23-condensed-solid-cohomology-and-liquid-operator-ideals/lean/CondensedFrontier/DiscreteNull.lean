import CondensedFrontier.Evaluate

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

open MonoidalClosed
local notation "S" => LiquidNullSequence.Seq
variable {T U : LightProfinite.{0}} {B : Type} [AddCommGroup B]

def evalTrace (x : Terms B) : LocallyConstant S B :=
  traceLC ((hom_prodZ_discrete_equiv B).symm x)

lemma evalTrace_val (x : Terms B) (i : ℕ) : evalTrace x (OnePoint.some i) = x i :=
  DFunLike.congr_fun ((hom_prodZ_discrete_equiv B).apply_symm_apply x) i

def jointTrace (a : LocallyConstant T (Terms B)) : LocallyConstant (S × T) B where
  toFun z := evalTrace (a z.2) z.1
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨s,t⟩
    have ha := (IsLocallyConstant.iff_eventually_eq _).mp a.isLocallyConstant t
    have hs := (IsLocallyConstant.iff_eventually_eq _).mp (evalTrace (a t)).isLocallyConstant s
    filter_upwards [((continuous_snd.tendsto (s,t)).eventually ha),
      ((continuous_fst.tendsto (s,t)).eventually hs)] with z hz hw
    change a z.2 = a t at hz
    change evalTrace (a z.2) z.1 = evalTrace (a t) s
    rw [hz]
    exact hw

def makeSection (a : Fr T ⟶ disc (Terms B)) : Fr T ⟶ nullObject (disc B) :=
  let v := (readLC (S ⊗ T)).symm (jointTrace (readLC T a))
  have hv : freeProfinite.map (point OnePoint.infty ▷ T) ≫ v = 0 := by
    apply (readLC _).injective
    rw [map_zero]
    apply LocallyConstant.ext
    intro z
    unfold v
    erw [readLC_pull,AddEquiv.apply_symm_apply]
    exact traceLC_inf ((hom_prodZ_discrete_equiv B).symm (readLC T a z.2))
  curry (sectionFactor T ⟨v,hv⟩)

lemma make_eval (a : Fr T ⟶ disc (Terms B)) (i : ℕ) (t : T) :
    readLC T (makeSection a ≫ item _ i) t = readLC T a t i := by
  rw [read_item,makeSection,uncurry_curry,projection_factor]
  unfold FrMap
  rw [readLC_pull]
  dsimp only
  erw [AddEquiv.apply_symm_apply]
  exact evalTrace_val (readLC T a t) i

def makeHom (B : Type) [AddCommGroup B] (T : LightProfinite.{0}) :
    (Fr T ⟶ disc (Terms B)) →+ (Fr T ⟶ nullObject (disc B)) :=
  AddMonoidHom.mk' makeSection (by
    intro f g
    apply discrete_ext
    intro i
    apply (readLC T).injective
    apply LocallyConstant.ext
    intro t
    rw [make_eval,Preadditive.add_comp,map_add (readLC T (A := B)),
      LocallyConstant.add_apply,make_eval,make_eval,map_add]
    rfl)

lemma make_pull (B : Type) [AddCommGroup B] (p : U ⟶ T) (f : Fr T ⟶ disc (Terms B)) :
    makeHom B U (freeProfinite.map p ≫ f) = freeProfinite.map p ≫ makeHom B T f := by
  apply discrete_ext
  intro i
  apply (readLC U).injective
  apply LocallyConstant.ext
  intro t
  change readLC U (makeSection _ ≫ _) _ = readLC U ((_ ≫ makeSection _) ≫ _) _
  rw [make_eval,Category.assoc,readLC_pull,readLC_pull,make_eval]

def finiteMap (B : Type) [AddCommGroup B] : disc (Terms B) ⟶ nullObject (disc B) :=
  homOfFreeSections (makeHom B) (make_pull B)

lemma finite_eval (a : Fr T ⟶ disc (Terms B)) (i : ℕ) (t : T) :
    readLC T ((a ≫ finiteMap B) ≫ item _ i) t = readLC T a t i := by
  rw [finiteMap,homOfFreeSections_spec]
  exact make_eval _ _ _
def truncated (f : Fr T ⟶ nullObject (disc B)) (n : ℕ) :
    LocallyConstant T (Terms B) :=
  ∑ i ∈ Finset.range n, (readLC T (f ≫ item _ i)).map (Finsupp.single i)

lemma truncated_eval (f : Fr T ⟶ nullObject (disc B)) (n i : ℕ) (t : T) :
    truncated f n t i = if i < n then readLC T (f ≫ item _ i) t else 0 := by
  induction n with
  | zero => simp [truncated]
  | succ n ih =>
    rw [truncated,Finset.sum_range_succ,LocallyConstant.add_apply,Finsupp.add_apply]
    change truncated f n t i + Finsupp.single n (readLC T (f ≫ item _ n) t) i = _
    rw [ih,Finsupp.single_apply]
    by_cases e : n = i
    · subst n; simp
    simp only [ite_eq_right e,add_zero,show i < n+1 ↔ i < n by omega]

theorem finite_iso (B : Type) [AddCommGroup B] : IsIso (finiteMap B) := by
  apply SolidDerivedAPI.iso_of_free_tests
  intro T
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun f : Fr T ⟶ disc (Terms B) => f ≫ finiteMap B)
  constructor
  · intro f g h
    dsimp only at h
    apply (readLC T).injective
    apply LocallyConstant.ext
    intro t
    apply Finsupp.ext
    intro i
    rw [← finite_eval,← finite_eval,h]
  intro f
  obtain ⟨n,hn⟩ := zeroTail (readFamily (uncurry f)) (readFamily_infty _)
  refine ⟨(readLC T).symm (truncated f n), discrete_ext ?_⟩
  intro i
  apply (readLC T).injective
  apply LocallyConstant.ext
  intro t
  rw [finite_eval,AddEquiv.apply_symm_apply,truncated_eval]
  split
  · rfl
  · rw [read_discrete,hn i (by omega) t]

end CondensedFrontier
