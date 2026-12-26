import AlgebraicLifting.LogConcave.FanMatrix
import AlgebraicLifting.LogConcave.FanSimple
import AlgebraicLifting.LogConcave.Families

/-! Index one and reverse Cauchy-Schwarz for the three-dimensional support matrix. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

open Matrix MixedVolume Facet

variable [Fintype ρ] {D : Chamber 2 ρ} {r : ρ → ℝ} {A : Matrix ρ ρ ℝ}

def bilinear (A : Matrix ρ ρ ℝ) (x y : ρ → ℝ) := x ⬝ᵥ (A *ᵥ y)

/-- Matrix of the unnormalized mixed volume with the third slot fixed. -/
structure SupportMatrix (D : Chamber 2 ρ) (r : ρ → ℝ) (A : Matrix ρ ρ ℝ) : Prop where
  symmetric : A.IsSymm
  offdiag : ∀ i j, i ≠ j → 0 ≤ A i j
  represents : ∀ h ∈ D.C, ∀ k ∈ D.C,
    mixedVolume ![D.K h,D.K k,D.K r] = bilinear A h k

theorem support_matrix (hr : r ∈ D.C) : ∃ A, SupportMatrix D r A := by
  classical
  choose e he using fun i => exists_facetCoordinates (D.L i) (D.nonzero ⟨r,hr⟩ i)
  obtain ⟨t,ht,hm⟩ := move_all hr
  exact ⟨areaMatrix D e r t,areaMatrix_symm he hr ht hm,areaMatrix_offdiag he hr ht hm,
    fun _ hh _ hk => areaMatrix_represents he hr ht hm hh hk⟩

theorem bilinear_symm (ha : A.IsSymm) (x y : ρ → ℝ) : bilinear A x y = bilinear A y x := by
  rw [bilinear,dotProduct_mulVec,← mulVec_transpose,ha.eq,dotProduct_comm]
  rfl

theorem bilinear_right (A : Matrix ρ ρ ℝ) (z x y : ρ → ℝ) (t : ℝ) :
    bilinear A z (x - t • y) = bilinear A z x - t * bilinear A z y := by
  simp only [bilinear,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]

theorem bilinear_quad (ha : A.IsSymm) (x y : ρ → ℝ) (t : ℝ) :
    bilinear A (x - t • y) (x - t • y) =
      bilinear A x x - 2*t*bilinear A x y + t^2*bilinear A y y := by
  rw [bilinear_right,bilinear_symm ha _ x,bilinear_symm ha _ y,bilinear_right,bilinear_right,
    bilinear_symm ha y x]
  ring

theorem SupportMatrix.diagonal (ha : SupportMatrix D r A) (hr : r ∈ D.C)
    {h : ρ → ℝ} (hh : h ∈ D.C) : 0 < bilinear A h h := by
  rw [← ha.represents _ hh _ hh]
  let g : Fin 3 → ρ → ℝ := ![h,h,r]
  have hg (i) : g i ∈ D.C := by fin_cases i <;> first | exact hh | exact hr
  have he : ![D.K h,D.K h,D.K r] = fun i => D.K (g i) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact D.family.positive ⟨r,hr⟩ g hg

/-- Minkowski's second inequality on a small support-number perturbation
gives nonpositivity on the entire orthogonal hyperplane. -/
theorem SupportMatrix.hyperplane (ha : SupportMatrix D r A) (hr : r ∈ D.C)
    (x : ρ → ℝ) (hx : bilinear A r x = 0) : bilinear A x x ≤ 0 := by
  obtain ⟨t,ht,hh⟩ := shrink hr x
  have hb := form_support (show (0 : Fin 3) ≠ 1 by decide) (D.body hr) (D.body hh)
  rw [form_three,form_three,form_three,ha.represents _ hr _ hr,
    ha.represents _ hh _ hh,ha.represents _ hh _ hr,
    bilinear_quad ha.symmetric,bilinear_symm ha.symmetric (r - t • x) r,bilinear_right,hx] at hb
  have hp := ha.diagonal hr hr
  apply nonpos_of_mul_nonpos_left _ (mul_pos hp (sq_pos_of_pos ht))
  linarith only [hb]

/-- Rebase the negative hyperplane at any positive direction, allowing
translations in the radical. -/
theorem SupportMatrix.rebase (ha : SupportMatrix D r A) (hr : r ∈ D.C)
    (u : ρ → ℝ) (hu : 0 < bilinear A u u) (x : ρ → ℝ)
    (hx : bilinear A u x = 0) : bilinear A x x ≤ 0 := by
  have hn : bilinear A r u ≠ 0 := fun e => hu.not_ge (ha.hyperplane hr u e)
  let t := bilinear A r x / bilinear A r u
  have he : bilinear A r (x - t • u) = 0 := by
    rw [bilinear_right,div_mul_cancel₀ _ hn,sub_self]
  have h := ha.hyperplane hr _ he
  rw [bilinear_quad ha.symmetric,bilinear_symm ha.symmetric x u,hx] at h
  linarith only [h,mul_nonneg (sq_nonneg t) hu.le]

/-- Reverse Cauchy-Schwarz for arbitrary real support variations. -/
theorem SupportMatrix.reverse_cs (ha : SupportMatrix D r A) (hr : r ∈ D.C)
    (u : ρ → ℝ) (hu : 0 < bilinear A u u) (x : ρ → ℝ) :
    bilinear A u u * bilinear A x x ≤ bilinear A u x ^ 2 := by
  let t := bilinear A u x / bilinear A u u
  have he : bilinear A u (x - t • u) = 0 := by
    rw [bilinear_right,div_mul_cancel₀ _ hu.ne',sub_self]
  have h := ha.rebase hr u hu _ he
  rw [bilinear_quad ha.symmetric,bilinear_symm ha.symmetric x u] at h
  unfold t at h
  field_simp at h
  linarith only [h]

theorem SupportMatrix.alexandrov (ha : SupportMatrix D r A) (hr : r ∈ D.C)
    {h k : ρ → ℝ} (hh : h ∈ D.C) (hk : k ∈ D.C) :
    mixedVolume ![D.K h,D.K h,D.K r] * mixedVolume ![D.K k,D.K k,D.K r] ≤
      mixedVolume ![D.K h,D.K k,D.K r] ^ 2 := by
  rw [ha.represents _ hh _ hh,ha.represents _ hk _ hk,ha.represents _ hh _ hk]
  exact ha.reverse_cs hr h (ha.diagonal hr hh) k

end AlgebraicLifting.LogConcave.Fan
