import AlgebraicLifting.LogConcave.Index

/-! A local Cauchy inequality on the nonpositive hyperplane. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Filter Topology Finset
open scoped Pointwise
variable {ρ : Type} {C : Set (ρ → ℝ)}
variable {A B : (ρ → ℝ) → (ρ → ℝ) → ℝ}
variable {x y u z : ρ → ℝ}


theorem on_kernel (a : PositiveForm C A) (h : IndexOne C A)
    (hu : u ∈ C) (hx : x ∈ C) (hy : y ∈ C) (he : A u x = A u y) :
    quad A x y ≤ 0 := by
  have hh := h u hu x hx y hy
  rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)] at hh
  exact nonpos_of_mul_nonpos_right hh (a.pos _ hu _ hu)

theorem row_bound (a : PositiveForm C A) (h : IndexOne C A) (c : Rays C)
    (hu : u ∈ C) (hz : z ∈ C) :
    ∃ K : ℝ, ∀ x ∈ C, ∀ y ∈ C, A u x = A u y →
      (A z x - A z y)^2 ≤ K * (-quad A x y) := by
  let K := (A u z)^2 / A u u
  have hk : 0 < K := div_pos (sq_pos_of_pos (a.pos _ hu _ hz)) (a.pos _ hu _ hu)
  have ek : A u u * K = A u z ^ 2 := mul_div_cancel₀ _ (a.pos _ hu _ hu).ne'
  refine ⟨K, ?_⟩
  intro x hx y hy he
  let t := (A z x - A z y) / K
  have et : A z x - A z y = t * K := (div_mul_cancel₀ _ hk.ne').symm
  obtain ⟨v,hv,w,hw,ef,ed⟩ := realize a a c hx hy hu hz t
  have hh := h u hu v hv w hw
  rw [ef, ed, he, sub_self, zero_add, mul_pow, ← ek, et] at hh
  have h' : quad A x y + t^2*K ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (a.pos _ hu _ hu)
    linarith only [hh, mul_nonneg (a.pos _ hu _ hu).le
      (mul_nonneg (sq_nonneg t) (a.pos _ hz _ hz).le)]
  rw [et]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le h']

variable [Fintype ρ]

/-- Summing the coordinate inequalities obtained by moving one support. -/
theorem coordinate_bound (a : PositiveForm C A) (h : IndexOne C A) (c : Rays C)
    (hu : u ∈ C) (ho : IsOpen C) (G : ρ → (ρ → ℝ) → ℝ)
    (hg : ∀ z ∈ C, ∀ x ∈ C, A z x = ∑ i, z i * G i x) (i : ρ) :
    ∃ K : ℝ, ∀ x ∈ C, ∀ y ∈ C, A u x = A u y →
      (G i x - G i y)^2 ≤ K * (-quad A x y) := by
  classical
  let f := fun t : ℝ => u + t • Pi.single i (1 : ℝ)
  have hf : Continuous f := by unfold f; fun_prop
  have hf' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ C :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin (ho.mem_nhds (by simpa [f] using hu))
  obtain ⟨t,hz,ht'⟩ := (hf'.and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht'
  have he (x) (hx : x ∈ C) : A (f t) x = A u x + t * G i x := by
    rw [hg _ hz _ hx, hg _ hu _ hx]
    simp [f, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, mul_ite]
  obtain ⟨K,hk⟩ := row_bound a h c hu hz
  refine ⟨K/t^2, ?_⟩
  intro x hx y hy e
  have hh := hk x hx y hy e
  rw [he _ hx, he _ hy, e, add_sub_add_left_eq_sub, ← mul_sub, mul_pow] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos ht)]
  exact hh

end AlgebraicLifting.LogConcave
