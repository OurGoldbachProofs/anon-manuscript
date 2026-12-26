import AlgebraicLifting.HStar.CapLowering

/-! Strictly convex lifting followed by a generic refinement. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}

/-- Squared distance to the centre on the upper rows. -/
def quadratic (v : α → Fin d → ℝ) (o : α) : Option α → ℝ
  | none => 0
  | some i => (v i - v o) ⬝ᵥ (v i - v o)

def slope (v : α → Fin d → ℝ) (o i : α) :=
  pack (- quadratic v o (some i)) ((2 : ℝ) • (v i - v o))

theorem quadratic_nonneg (v : α → Fin d → ℝ) (o : α) (i : Option α) :
    0 ≤ quadratic v o i := by
  cases i with
  | none => exact le_rfl
  | some i =>
    rw [quadratic,dotProduct]
    exact sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem slope_gap (v : α → Fin d → ℝ) (o i j : α) :
    quadratic v o (some j) - capRows v o (some j) (slope v o i) =
    (v j - v i) ⬝ᵥ (v j - v i) := by
  rw [normal_some,slope,eval_pack,dotProduct_smul,smul_eq_mul,quadratic,quadratic]
  conv_rhs => rw [← sub_sub_sub_cancel_right (v j) (v i) (v o)]
  generalize (v j - v o) = a
  generalize (v i - v o) = b
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm b a]
  ring

theorem slope_eval (v : α → Fin d → ℝ) (o i : α) :
    capRows v o (some i) (slope v o i) = quadratic v o (some i) := by
  have h := slope_gap v o i i
  rw [sub_self,zero_dotProduct] at h
  exact (sub_eq_zero.mp h).symm

theorem slope_lt (hv : Injective v) {i j : α} (hne : j ≠ i) :
    capRows v o (some j) (slope v o i) < quadratic v o (some j) := by
  apply sub_pos.mp
  rw [slope_gap]
  exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (fun he =>
    hne (hv (sub_eq_zero.mp (dotProduct_self_eq_zero.mp he.symm))))

variable {b : Option α → ℝ}

theorem perturbed_touch (hv : Injective v) (hb : Lowered v o b) (i : Option α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ x,
      capRows v o i x = (b + ε • quadratic v o) i ∧
      ∀ j, j ≠ i → capRows v o j x < (b + ε • quadratic v o) j := by
  cases i with
  | none =>
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ⟨pack (-1) 0,by simp [normal_none,pack,hb.base,quadratic],?_⟩
    rintro (_|j) hj
    · exact (hj rfl).elim
    have hp : 0 ≤ ε * quadratic v o (some j) :=
      mul_nonneg (le_of_lt (show 0 < ε from hε)) (quadratic_nonneg _ _ _)
    simp only [normal_some,eval_pack,dotProduct_zero,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [hb.pos (some j)]
  | some i =>
    obtain ⟨x,hx,hi,h0⟩ := hb.touch i
    have hc : Continuous (fun ε : ℝ => capRows v o none (x + ε • slope v o i)) :=
      (capRows v o none).continuous_of_finiteDimensional.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hl := hc.continuousAt.eventually_lt (continuousAt_const (y := b none))
      (x₀ := (0 : ℝ)) (by simpa)
    filter_upwards [self_mem_nhdsWithin, hl.filter_mono nhdsWithin_le_nhds] with ε hε hε0
    refine ⟨x + ε • slope v o i,?_,?_⟩
    · rw [map_add,map_smul,hi,slope_eval,Pi.add_apply,Pi.smul_apply]
    rintro (_|j) hj
    · simpa [quadratic] using hε0
    rw [map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact add_lt_add_of_le_of_lt (hx _) (mul_lt_mul_of_pos_left
      (slope_lt hv (fun he => hj (congrArg some he))) hε)

/-- A small strictly convex height correction exposes every point, then
generic heights preserve all requested incidences of the coarser caps. -/
theorem regular_lowering [Fintype α] (hv : Injective v) (hb : Lowered v o b) :
    ∃ h, Regular (capRows v o) h ∧ Refines (capRows v o) b h := by
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ∃ x,
      capRows v o i x = (b + ε • quadratic v o) i ∧
      ∀ j, j ≠ i → capRows v o j x < (b + ε • quadratic v o) j :=
    eventually_all.mpr (perturbed_touch hv hb)
  have hc : Continuous (fun ε : ℝ => b + ε • quadratic v o) := by fun_prop
  have hr : ∀ᶠ ε : ℝ in 𝓝[>] 0, Refines (capRows v o) b (b + ε • quadratic v o) :=
    hc.continuousWithinAt.eventually (show ∀ᶠ s in 𝓝 (b + (0 : ℝ) • quadratic v o),
        Refines (capRows v o) b s by simpa using refinement_near (capRows v o) b)
  obtain ⟨ε,hε,he,hk⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (ht.and hr)).exists
  have hp (i) : 0 < (b + ε • quadratic v o) i :=
    add_pos_of_pos_of_nonneg (hb.pos i) (mul_nonneg hε.le (quadratic_nonneg v o i))
  exact generic_refinement hb.refines hk hp (essential_of_touch hp he)

end AlgebraicLifting.HStar.Cap
