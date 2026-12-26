import AlgebraicLifting.MultiResultant.Transfer
import AlgebraicLifting.MultiResultant.Incidence
import AlgebraicLifting.Intersection.GradedCenter

/-! Valuative specialization of the universal point, including points outside the affine chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open IsLocalRing

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}
variable {K L R : Type} [Field K] [Field L] [CommRing R]

theorem reduce_point (A : ValuationSubring L) (c : Index τ d → A) (y : β ⊕ ι → L)
    (hy : Admissible τ y) (hz : ∀ i, value (A.subtype ∘ c) i y = 0) :
    ∃ z : β ⊕ ι → ResidueField A, (∀ j, ∃ i, Sum.elim id τ i = j ∧ z i = 1) ∧
      ∀ i, value (residue A ∘ c) i z = 0 := by
  let t := Sum.elim (id : β → β) τ
  obtain ⟨k,hk,hn,hm⟩ := block_maximum A y hy
  let u j := (y (k j))⁻¹
  have hv (i) : A.valuation (u (t i) * y i) ≤ 1 := by
    unfold u
    rw [mul_comm,← div_eq_mul_inv,map_div₀]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr (hn _)))).mpr (hm i)
  let z (i) : A := ⟨u (t i) * y i,A.mem_of_valuation_le_one _ (hv i)⟩
  have hu (j) : z (k j) = 1 := by
    apply Subtype.ext
    change u (t (k j)) * y (k j) = 1
    rw [show t (k j) = j from hk j]
    exact inv_mul_cancel₀ (hn j)
  have he (i) : value c i z = 0 := by
    apply Subtype.ext
    change A.subtype (value c i z) = 0
    rw [map_value,show A.subtype ∘ z = rescale t u y from rfl]
    exact (value_rescale _ _ _ _).trans (by rw [hz,mul_zero])
  refine ⟨residue A ∘ z,fun j => ⟨k j,hk j,by simp [hu]⟩,fun i => ?_⟩
  rw [← map_value,he,map_zero]

variable [IsAlgClosed K]

theorem specialize_point (φ : R →+* L) (hφ : Function.Injective φ) (f : R →+* K)
    (c : Index τ d → R) (y : β ⊕ ι → L) (hy : Admissible τ y)
    (hz : ∀ i, value (φ ∘ c) i y = 0) :
    ∃ x : β ⊕ ι → K, Admissible τ x ∧ ∀ i, value (f ∘ c) i x = 0 := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨A,ha,hb⟩ := Intersection.Graded.center φ hφ (RingHom.ker f)
  let ψ := φ.codRestrict A.toSubring (fun a => A.mem_of_valuation_le_one _ (ha a))
  let g := (residue A).comp ψ
  have he (a) : f a = 0 ↔ g a = 0 := by
    rw [← RingHom.mem_ker,hb,show g a = residue A (ψ a) from rfl,residue_eq_zero_iff,
      A.valuation_lt_one_iff]
    rfl
  obtain ⟨z,hn,hz'⟩ := reduce_point A (ψ ∘ c) y hy hz
  exact transfer f g he c z hn hz'

theorem of_incidence_ker (c : Index τ d → K)
    (h : RingHom.ker (incidence τ d) ≤ RingHom.ker (spec c)) :
    ∃ x : β ⊕ ι → K, Admissible τ x ∧ ∀ i, value c i x = 0 := by
  let B := CoeffRing τ d ⧸ RingHom.ker (incidence τ d)
  let f : B →+* K := Ideal.Quotient.lift _ (spec c) (fun _ ha => h ha)
  let a : Index τ d → B := Ideal.Quotient.mk _ ∘ X
  let L := FractionRing (Parameters τ d)
  let incl := algebraMap (Parameters τ d) L
  let φ := incl.comp (incidence τ d).kerLift
  have hinj : Function.Injective φ :=
    (IsFractionRing.injective (Parameters τ d) L).comp (incidence τ d).kerLift_injective
  have hf : f ∘ a = c := funext fun i => eval₂Hom_X' _ _ i
  have he : φ ∘ a = incl ∘ generic τ d := funext fun i => congrArg incl (eval₂Hom_X' _ _ i)
  rw [← hf]
  apply specialize_point φ hinj f a (incl ∘ chart τ d)
  · exact fun j => ⟨.inl j,rfl,by simp [chart]⟩
  intro i
  rw [he,← map_value,generic_zero,map_zero]

end AlgebraicLifting.MultiResultant
