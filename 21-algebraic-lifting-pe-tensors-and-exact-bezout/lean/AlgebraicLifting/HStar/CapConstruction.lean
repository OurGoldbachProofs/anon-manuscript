import AlgebraicLifting.HStar.CapPerturb
import AlgebraicLifting.HStar.CapGlue

/-! Existence of a simple cap over an arbitrary finite configuration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}

variable [Fintype α] {b h : Option α → ℝ}

/-- Simultaneous tightness transfers to the flat cap, where a minorant at
the lower truncation is strict throughout the interior. -/
theorem no_base_contact (ho : v o ∈ interior (convexHull ℝ (Set.range v)))
    (hr : Regular (capRows v o) h) {i : α}
    (hi : v i ∈ interior (convexHull ℝ (Set.range v)))
    {x : V d} (hx : x ∈ region (capRows v o) h)
    (he : capRows v o (some i) x = h (some i)) (hn : capRows v o none x = h none) : False := by
  obtain ⟨z,hz,ha⟩ := transfer_tight hr (flat_compact ho) hr.persists hx
  have hu (j : α) : normal (v o) (v j) z ≤ 1 := hz (some j)
  have h₀ : -z 0 = 1 := ha (show none ∈ active (capRows v o) h x from hn)
  have h₁ : normal (v o) (v i) z = 1 := ha (show some i ∈ active (capRows v o) h x from he)
  exact (interior_strict hu (by linarith) _ hi).ne h₁

/-- On the lowered cap tight boundary rows all have height one. Their convex
hull therefore lies in a single supporting hyperplane. -/
theorem boundary_disjoint (ho : v o ∈ interior (convexHull ℝ (Set.range v)))
    (hb : Lowered v o b) (hr : Regular (capRows v o) h) (hm : Refines (capRows v o) b h)
    {x : V d} (hx : x ∈ region (capRows v o) h) :
    Disjoint (convexHull ℝ (v '' {i | capRows v o (some i) x = h (some i) ∧
      v i ∉ interior (convexHull ℝ (Set.range v))})) (interior (convexHull ℝ (Set.range v))) := by
  obtain ⟨z,hz,ha⟩ := transfer_tight hr (flat_compact ho) hm hx
  have hu (j : α) : normal (v o) (v j) z ≤ 1 := (hz (some j)).trans (hb.bound j)
  have h₀ : z 0 < 1 := by
    rw [← normal_self (v o) z]
    exact (hz (some o)).trans_lt (hb.inner o ho)
  rw [Set.disjoint_left]
  intro y hy hin
  apply (interior_strict hu h₀ _ hin).not_ge
  refine lower_hull ?_ _ hy
  rintro _ ⟨i,⟨hi,hi'⟩,rfl⟩
  have he : capRows v o (some i) z = b (some i) :=
    ha (show some i ∈ active (capRows v o) h x from hi)
  exact he.trans (hb.outer i hi')

/-- Every finite injective configuration with a distinguished interior point has
a bounded simple cap with precisely the prescribed rows, with all boundary
simplices on the boundary and all interior rows separate from the base. -/
theorem nonempty (hv : Injective v) (ho : v o ∈ interior (convexHull ℝ (Set.range v))) :
    Nonempty (Cap v o) := by
  obtain ⟨b,hb⟩ := lowered_exists ho
  obtain ⟨h,hr,hm⟩ := regular_lowering hv hb
  let D := hr.chamber (flat_compact ho)
  have hh : h ∈ D.C := hr.mem
  refine ⟨D,h,hh,rfl,?_,?_,?_⟩
  · rintro i hi ⟨x,hx,he,hn⟩
    exact no_base_contact ho hr hi hx he hn
  · exact fun _ hx => boundary_disjoint ho hb hr hm hx
  exact fun i => appears_at_vertex hh (show none ≠ some i by simp)

end AlgebraicLifting.HStar.Cap
