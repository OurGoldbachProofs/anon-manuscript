import CondensedDeep.Discrete

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {A : Type} [AddCommGroup A]
local notation "N∞" => LiquidNullSequence.Seq

def traceLC (f : ProdZ ⟶ disc A) : LocallyConstant N∞ A :=
  readLC N∞ (etaLift ≫ f)

lemma traceLC_inf (f : ProdZ ⟶ disc A) : traceLC f OnePoint.infty = 0 := by
  have h := readLC_pull (point OnePoint.infty) (etaLift ≫ f) PUnit.unit
  rw [← Category.assoc, etaLift_vanishes, zero_comp, map_zero (readLC Point (A := A))] at h
  exact h.symm

lemma traceLC_finite (f : ProdZ ⟶ disc A) :
    (Function.support fun n : ℕ => traceLC f (OnePoint.some n)).Finite := by
  let u : LocallyConstant (PUnit.{1} × N∞) A :=
    LocallyConstant.comap ⟨Prod.snd, continuous_snd⟩ (traceLC f)
  obtain ⟨N,hN⟩ := zeroTail u (fun _ => traceLC_inf f)
  apply (Set.finite_lt_nat N).subset
  intro n hn
  exact lt_of_not_ge (fun h => hn (hN n h PUnit.unit))

def coeff (A : Type) [AddCommGroup A] : (ProdZ ⟶ disc A) →+ (ℕ →₀ A) :=
  AddMonoidHom.mk' (fun f => Finsupp.ofSupportFinite _ (traceLC_finite f)) (by
    intro f g
    apply Finsupp.ext
    intro n
    change readLC _ (etaLift ≫ (f+g)) (OnePoint.some n) = _ + _
    rw [Preadditive.comp_add, map_add]
    rfl)

lemma coeff_apply (f : ProdZ ⟶ disc A) (n : ℕ) :
    coeff A f n = traceLC f (OnePoint.some n) := rfl

theorem coeff_injective : Function.Injective (coeff A) := by
  intro f g h
  apply (unitSequence_universal (disc_solid A)).injective
  apply (cancel_epi (cokernel.π base)).mp
  change cokernel.π base ≫ eta ≫ f = cokernel.π base ≫ eta ≫ g
  rw [← Category.assoc, eta_π, ← Category.assoc, eta_π]
  apply (readLC N∞).injective
  apply LocallyConstant.ext
  intro x
  change traceLC f x = traceLC g x
  induction x using OnePoint.rec with
  | infty => rw [traceLC_inf, traceLC_inf]
  | coe n => exact DFunLike.congr_fun h n

lemma extendTrace (v : LocallyConstant N∞ A) (h : v OnePoint.infty = 0) :
    ∃ f : ProdZ ⟶ disc A, traceLC f = v := by
  let u := (readLC N∞).symm v
  have hu : base ≫ u = 0 := by
    apply (readLC Point).injective
    rw [map_zero]
    apply LocallyConstant.ext
    intro x
    refine (readLC_pull (point OnePoint.infty) u x).trans ?_
    rw [show readLC N∞ u = v from AddEquiv.apply_symm_apply _ _]
    exact h
  obtain ⟨f,hf⟩ := (unitSequence_universal (disc_solid A)).surjective (cokernel.desc base u hu)
  change eta ≫ f = _ at hf
  refine ⟨f, ?_⟩
  unfold traceLC
  rw [← eta_π, Category.assoc, hf, cokernel.π_desc]
  exact AddEquiv.apply_symm_apply _ _

theorem coeff_surjective : Function.Surjective (coeff A) := by
  classical
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨f,rfl⟩ := ha
    obtain ⟨g,rfl⟩ := hb
    exact ⟨f+g, map_add _ _ _⟩
  | single k b =>
    let v := (coordDelta k).map (fun z => z • b)
    obtain ⟨f,hf⟩ := extendTrace v (by
      change coordDelta k OnePoint.infty • b = 0
      rw [coordDelta_infty, zero_smul])
    refine ⟨f, ?_⟩
    apply Finsupp.ext
    intro n
    rw [coeff_apply, hf]
    change coordDelta k (OnePoint.some n) • b = _
    rw [coordDelta_apply k (OnePoint.some n)]
    by_cases hn : n = k
    · subst n; simp
    · simp [hn]

/-- Additive, with coordinate n obtained by pulling back on the n-th Dirac vector. -/
def hom_prodZ_discrete_equiv (A : Type) [AddCommGroup A] :
    (ProdZ ⟶ disc A) ≃+ (ℕ →₀ A) :=
  AddEquiv.ofBijective (coeff A) ⟨coeff_injective, coeff_surjective⟩

lemma transpose_right (f : ProdZ ⟶ disc A) (n : ℕ) :
    coeff A (right ≫ f) n = coeff A f (n+1) := by
  rw [coeff_apply, coeff_apply, traceLC, traceLC, ← Category.assoc, ← etaLift_step,
    Category.assoc]
  exact readLC_pull step _ _

end CondensedDeep
