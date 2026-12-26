import AlgebraicLifting.HStar.CapRows

/-! Interior points and supporting directions for a bounded cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}

theorem row_some (B : Cap v o) (i : α) :
    B.D.L (some i) = normal (v o) (v i) := by rw [B.rows,normal_some]

theorem row_none (B : Cap v o) (x : V d) :
    B.D.L none x = -x 0 := by rw [B.rows,normal_none]

variable [Fintype α]

/-- Boundedness of the cap forces the centre to be in the interior of the primal hull. -/
theorem centre_mem (B : Cap v o) : v o ∈ interior (convexHull ℝ (Set.range v)) := by
  classical
  obtain ⟨i,_,hi⟩ := exists_min_image univ B.h ⟨none,mem_univ _⟩
  have hp := B.D.pos B.mem i
  let E := (B.D.K B.h).extremePoints ℝ
  have : Finite E := (polytope B.mem).1
  have hh : ∀ᶠ y in 𝓝 (v o), ∀ x : E, (normal (v o) y - normal (v o) (v o)) x.val < B.h i := by
    rw [eventually_all]
    intro x
    have hc : Continuous (fun y => (normal (v o) y - normal (v o) (v o)) x.val) :=
      (normal_continuous _ _).sub continuous_const
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hh] with y hy
  by_contra hn
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range v)) ((Set.finite_range v).isClosed_convexHull ℝ) hn
  have hfo := hf _ (subset_convexHull ℝ _ (Set.mem_range_self o))
  have ht := sub_pos.mpr hfo
  let t := B.h i / (r - f (v o))
  have ht0 : 0 < t := div_pos hp ht
  obtain ⟨z,hz⟩ := affine_functional (v o) (t • f) (-(t * f (v o)))
  have he (w) : normal (v o) w z = t * (f w - f (v o)) := by
    rw [hz,smul_apply,smul_eq_mul,mul_sub,sub_eq_add_neg]
  have ho : z 0 = 0 := by simpa [normal_self] using he (v o)
  have hc : t * (r-f (v o)) = B.h i := div_mul_cancel₀ _ ht.ne'
  have hm : z ∈ B.D.K B.h := by
    rintro (_|j)
    · rw [B.row_none,ho,neg_zero]
      exact (B.D.pos B.mem _).le
    rw [B.row_some,he]
    refine le_trans ?_ (hi (some j) (mem_univ _))
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (hf _ (subset_convexHull ℝ _ (Set.mem_range_self j))).le _) ht0.le
  obtain ⟨x,hx,hmax⟩ := extreme_max (B.D.body B.mem).compact ⟨_,hm⟩
    (normal (v o) y - normal (v o) (v o))
  have hlt := (hmax _ hm).trans_lt (hy ⟨x,hx⟩)
  rw [LinearMap.sub_apply,he,he,sub_self,mul_zero,sub_zero,← hc] at hlt
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hr _) ht0).not_ge hlt.le

/-- At a face missing all interior rows, a supporting affine function of the
primal hull supplies a direction constant on the tight rows above the base. -/
theorem boundary_direction (B : Cap v o) {x : V d} (hx : x ∈ B.D.K B.h)
    (hb : ∀ i, B.D.L (some i) x = B.h (some i) →
      v i ∉ interior (convexHull ℝ (Set.range v))) :
    ∃ z : V d, 0 < z 0 ∧
      (∀ i, B.D.L (some i) x = B.h (some i) → B.D.L (some i) z = 0) ∧
      ∀ y ∈ interior (convexHull ℝ (Set.range v)), 0 < normal (v o) y z := by
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_open
    (convex_convexHull ℝ _).interior isOpen_interior (convex_convexHull ℝ _) (B.boundary x hx).symm
  obtain ⟨z,hz⟩ := affine_functional (v o) (-f) r
  have he (y) : normal (v o) y z = r - f y := by
    rw [hz,neg_apply,sub_eq_add_neg,add_comm]
  refine ⟨z,?_,?_,fun y hy => by rw [he]; exact sub_pos.mpr (hf _ hy)⟩
  · rw [← normal_self (v o) z,he]
    exact sub_pos.mpr (hf _ B.centre_mem)
  intro i hi
  rw [B.row_some,he]
  exact sub_eq_zero.mpr (le_antisymm
    (hr _ (subset_convexHull ℝ _ ⟨i,⟨hi,hb i hi⟩,rfl⟩))
    (upper_closed B.centre_mem hf _ (subset_convexHull ℝ _ (Set.mem_range_self i))))

theorem interior_row (B : Cap v o) {x : V d} (hx : x ∈ B.D.K B.h)
    {y : Fin d → ℝ} (hy : y ∈ interior (convexHull ℝ (Set.range v)))
    (hm : normal (v o) y ∈ normalCone (B.D.K B.h) x) :
    ∃ i, v i ∈ interior (convexHull ℝ (Set.range v)) ∧ B.D.L (some i) x = B.h (some i) := by
  by_contra hn
  obtain ⟨z,hp,hz,h⟩ := B.boundary_direction hx (fun i hi hi' => hn ⟨i,hi',hi⟩)
  have he : ∀ j ∈ active B.D.L B.h x, B.D.L j z ≤ 0 := by
    rintro (_|i) hi
    · rw [B.row_none]
      exact neg_nonpos.mpr hp.le
    exact (hz _ hi).le
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (feasible_direction hx _ he)).exists
  have hu := hm _ ht'
  rw [map_add,map_smul,smul_eq_mul] at hu
  exact (mul_pos ht (h y hy)).not_ge ((add_le_iff_nonpos_right _).mp hu)

theorem roof_interior_row (B : Cap v o) {x : V d} (hx : x ∈ (B.D.K B.h).extremePoints ℝ)
    (hn : B.D.L none x ≠ B.h none) :
    ∃ i, v i ∈ interior (convexHull ℝ (Set.range v)) ∧ B.D.L (some i) x = B.h (some i) := by
  by_contra hh
  obtain ⟨z,hp,hz,_⟩ := B.boundary_direction hx.1 (fun i hi hi' => hh ⟨i,hi',hi⟩)
  have he : z ∈ (system B.D.L (active B.D.L B.h x)).ker := by
    rw [LinearMap.mem_ker]
    funext j
    rcases j with ⟨_|i,hi⟩
    · exact (hn hi).elim
    exact hz _ hi
  rw [active_ker hx,Submodule.mem_bot] at he
  exact hp.ne' (congrFun he 0)

end AlgebraicLifting.HStar.Cap
