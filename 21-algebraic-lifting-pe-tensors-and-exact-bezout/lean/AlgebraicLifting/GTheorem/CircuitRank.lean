import AlgebraicLifting.GTheorem.Circuit

/-! The rank jump follows from a missing monomial not killed by the circuit functional. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise

variable {n k r : ℕ} {Q R : SquareForm n} {a : ℝ} {l : E n →ₗ[ℝ] ℝ}

theorem extra_radical (ha : a ≠ 0) (he : ∀ x, R x = Q x + a * (l x)^2)
    (hw : ∃ w ∈ Q.radical, l w ≠ 0) : R.radical = Q.radical ⊓ LinearMap.ker l := by
  obtain ⟨w,hw,hl⟩ := hw
  have hw' := mem_radical_iff'.mp hw
  ext x
  rw [Submodule.mem_inf,LinearMap.mem_ker,mem_radical_iff',mem_radical_iff']
  constructor
  · rintro ⟨hx,hx'⟩
    have h := hx' w
    rw [he,he,map_add l,add_comm x w,hw'.2,hw'.1] at h
    rw [he] at hx
    have h₀ : (2*a*l w)*l x = 0 := by linarith only [h,hx]
    have hz := (mul_eq_zero.mp h₀).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero ha) hl)
    refine ⟨⟨by simpa [hz] using hx,fun y => ?_⟩,hz⟩
    simpa only [he,map_add l,hz,zero_add,add_left_inj] using hx' y
  rintro ⟨⟨hx,hx'⟩,hz⟩
  exact ⟨by simp [he,hx,hz],fun y => by rw [he,he,map_add l,hz,zero_add,hx']⟩

theorem extra_rank (ha : a ≠ 0) (he : ∀ x, R x = Q x + a * (l x)^2)
    (hw : ∃ w ∈ Q.radical, l w ≠ 0) : nullity Q = nullity R + 1 := by
  unfold nullity
  rw [extra_radical ha he hw]
  obtain ⟨w,hw,hl⟩ := hw
  have ht : Q.radical ⊔ LinearMap.ker l = ⊤ := by
    apply top_unique
    intro x _
    let z := (l x / l w) • w
    refine Submodule.mem_sup.mpr ⟨z,Q.radical.smul_mem _ hw,x-z,?_,add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker,map_sub,show l z = l x from ?_,sub_self]
    unfold z
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hl]
  have e := Submodule.finrank_sup_add_finrank_inf_eq Q.radical (LinearMap.ker l)
  rw [ht,finrank_top] at e
  have e' := l.finrank_range_add_finrank_ker
  have sur : Surjective l := LinearMap.surjective_iff_ne_zero.mpr fun h => hl (by rw [h]; rfl)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self] at e'
  omega

def Extra (k r : ℕ) (Q R : SquareForm n) :=
  ∃ (l : E n →ₗ[ℝ] ℝ) (a : ℝ), 0 < a ∧
    (∀ x, R x = Q x + ((-1:ℝ)^(k-r) * a) * (l x)^2) ∧ ∃ w ∈ Q.radical, l w ≠ 0

theorem Extra.adds (h : Extra k r Q R) : Adds k r Q R := by
  obtain ⟨l,a,ha,he,hw⟩ := h
  exact ⟨l,a,ha,he,extra_rank (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ha.ne') he hw⟩

end AlgebraicLifting.GTheorem.McMullen
