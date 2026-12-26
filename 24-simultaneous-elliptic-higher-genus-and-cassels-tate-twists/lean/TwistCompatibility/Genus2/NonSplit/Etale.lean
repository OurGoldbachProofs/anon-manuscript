import TwistCompatibility.Genus2.NonSplit.Invariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

open Polynomial

variable {K I : Type} [Field K] [Fintype I]
variable (f : I → K[X]) (h : Pairwise (fun i j => IsCoprime (f i) (f j)))

def crtRing : AdjoinRoot (∏ i, f i) ≃+* ((i : I) → AdjoinRoot (f i)) :=
  (Ideal.quotEquivOfEq (Ideal.iInf_span_singleton (I := f) h).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun i => Ideal.span {f i})
      (fun _ _ ne => (Ideal.isCoprime_span_singleton_iff _ _).mpr (h ne)))

theorem crt_mk (g : K[X]) (i : I) :
    crtRing f h (AdjoinRoot.mk _ g) i = AdjoinRoot.mk (f i) g := rfl

def crt : AdjoinRoot (∏ i, f i) ≃ₐ[K] ((i : I) → AdjoinRoot (f i)) :=
  { crtRing f h with
    commutes' := by
      intro x
      funext i
      exact crt_mk f h (C x) i }

omit [Fintype I] in
theorem fields (hi : ∀ i, Irreducible (f i)) (i : I) :
    IsField (AdjoinRoot (f i)) := by
  let : Fact (Irreducible (f i)) := ⟨hi i⟩
  exact Field.toIsField _

abbrev squares (A : Type) [CommRing A] := (powMonoidHom (α := Aˣ) 2).range
abbrev squareClasses (A : Type) [CommRing A] := Aˣ ⧸ squares A

def units : (AdjoinRoot (∏ i, f i))ˣ ≃* ((i : I) → (AdjoinRoot (f i))ˣ) :=
  (Units.mapEquiv (crtRing f h).toMulEquiv).trans MulEquiv.piUnits

def classes : (AdjoinRoot (∏ i, f i))ˣ →* ((i : I) → squareClasses (AdjoinRoot (f i))) where
  toFun a i := QuotientGroup.mk' _ (units f h a i)
  map_one' := by ext i; simp
  map_mul' a b := by ext i; simp

theorem units_eval (a : (AdjoinRoot (∏ i, f i))ˣ) (g : K[X])
    (ha : a.val = AdjoinRoot.mk _ g) (i : I) :
    (units f h a i).val = AdjoinRoot.mk (f i) g := by
  change crtRing f h a.val i = _
  rw [ha,crt_mk]

theorem classes_surj : Function.Surjective (classes f h) := by
  intro y
  choose u hu using fun i => QuotientGroup.mk'_surjective (squares (AdjoinRoot (f i))) (y i)
  refine ⟨(units f h).symm u,?_⟩
  funext i
  change QuotientGroup.mk' _ (units f h ((units f h).symm u) i) = _
  rw [MulEquiv.apply_symm_apply,hu]

theorem classes_ker : (classes f h).ker = squares (AdjoinRoot (∏ i, f i)) := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha
    have hp (i : I) : ∃ b : (AdjoinRoot (f i))ˣ, b ^ 2 = units f h a i :=
      (QuotientGroup.eq_one_iff (N := squares _) _).mp (congrFun ha i)
    choose u hu using hp
    refine ⟨(units f h).symm u,?_⟩
    change ((units f h).symm u)^2 = _
    apply (units f h).injective
    rw [map_pow,MulEquiv.apply_symm_apply]
    exact funext hu
  rintro ⟨b,rfl⟩
  funext i
  exact (QuotientGroup.eq_one_iff (N := squares (AdjoinRoot (f i))) (units f h (b^2) i)).mpr
    ⟨units f h b i,by rw [map_pow]; rfl⟩

def unitQuotient {A B : Type} [CommGroup A] [CommGroup B] (m : A →* B) (N : Subgroup A)
    (e : m.ker = N) (s : Function.Surjective m) : (A ⧸ N) ≃* B :=
  (QuotientGroup.quotientMulEquivOfEq e.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective m s)

/-- Exact square-class map on the product algebra, before imposing the norm. -/
def squareEquiv : squareClasses (AdjoinRoot (∏ i, f i)) ≃*
    ((i : I) → squareClasses (AdjoinRoot (f i))) :=
  by
    let eqv := unitQuotient (A := (AdjoinRoot (∏ i, f i))ˣ)
      (B := (i : I) → squareClasses (AdjoinRoot (f i)))
      (classes f h) (squares (AdjoinRoot (∏ i, f i))) (classes_ker f h) (classes_surj f h)
    exact eqv

end TwistCompatibility.Genus2.NonSplit
