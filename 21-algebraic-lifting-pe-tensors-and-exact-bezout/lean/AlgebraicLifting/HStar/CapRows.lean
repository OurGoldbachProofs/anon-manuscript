import AlgebraicLifting.HStar.Config

/-! Affine evaluation and supporting functionals for the cap construction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}

/-- Affine evaluation in the coordinates centred at the distinguished point. -/
def normal (a y : Fin d → ℝ) : U d :=
  LinearMap.proj 0 + ∑ j : Fin d, (y j - a j) • LinearMap.proj j.succ

def pack (s : ℝ) (x : Fin d → ℝ) : V d := Fin.cons s x

theorem eval_normal (a y : Fin d → ℝ) (x : V d) :
    normal a y x = x 0 + (y-a) ⬝ᵥ Fin.tail x := by
  simp only [normal, LinearMap.add_apply, LinearMap.proj_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, dotProduct, Pi.sub_apply, Fin.tail]

theorem eval_pack (a y : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) :
    normal a y (pack s x) = s + (y-a) ⬝ᵥ x := by
  rw [eval_normal,pack,Fin.cons_zero,Fin.tail_cons]

theorem normal_self (a : Fin d → ℝ) (x : V d) :
    normal a a x = x 0 := by simp [eval_normal]

theorem normal_some (v : α → Fin d → ℝ) (o i : α) :
    capRows v o (some i) = normal (v o) (v i) := rfl

theorem normal_none (v : α → Fin d → ℝ) (o : α) (x : V d) :
    capRows v o none x = -x 0 := rfl

theorem normal_continuous (a : Fin d → ℝ) (x : V d) :
    Continuous fun y : Fin d → ℝ => normal a y x := by
  simp only [eval_normal,dotProduct,Pi.sub_apply]
  fun_prop

theorem affine_functional (a : Fin d → ℝ) (f : (Fin d → ℝ) →L[ℝ] ℝ) (b : ℝ) :
    ∃ z : V d, ∀ y, normal a y z = f y + b := by
  obtain ⟨u,hu⟩ := (dotProductEquiv ℝ (Fin d)).surjective f.toLinearMap
  have hm (w : Fin d → ℝ) : u ⬝ᵥ w = f w := by
    change dotProductEquiv ℝ (Fin d) u w = f w
    rw [hu]
    rfl
  refine ⟨pack (f a + b) u,fun y => ?_⟩
  rw [eval_pack,dotProduct_comm,hm,map_sub]
  ring

theorem upper_closed (ho : v o ∈ interior (convexHull ℝ (Set.range v)))
    {f : (Fin d → ℝ) →L[ℝ] ℝ} {r : ℝ}
    (h : ∀ y ∈ interior (convexHull ℝ (Set.range v)), f y < r)
    (y) (hy : y ∈ convexHull ℝ (Set.range v)) : f y ≤ r := by
  have hcl := (convex_convexHull ℝ (Set.range v)).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,ho⟩
  have hm : closure (interior (convexHull ℝ (Set.range v))) ⊆ {z | f z ≤ r} :=
    closure_minimal (fun z hz => (h z hz).le) (isClosed_le f.continuous continuous_const)
  rw [hcl] at hm
  exact hm (subset_closure hy)

theorem upper_hull {x : V d} (h : ∀ i, normal (v o) (v i) x ≤ 1)
    (y) (hy : y ∈ convexHull ℝ (Set.range v)) : normal (v o) y x ≤ 1 := by
  let f := dotProductEquiv ℝ (Fin d) (Fin.tail x)
  let r := 1 - x 0 + f (v o)
  have iff (z) : normal (v o) z x ≤ 1 ↔ f z ≤ r := by
    change normal (v o) z x ≤ 1 ↔ Fin.tail x ⬝ᵥ z ≤ 1 - x 0 + Fin.tail x ⬝ᵥ (v o)
    rw [eval_normal,dotProduct_comm,dotProduct_sub]
    constructor <;> intro he <;> linarith
  refine (iff y).mpr (convexHull_min ?_ (convex_halfSpace_le f.isLinear r) hy)
  rintro _ ⟨i,rfl⟩
  exact (iff _).mp (h i)

theorem lower_hull {x : V d} {a : Fin d → ℝ} {S : Set (Fin d → ℝ)}
    (h : ∀ z ∈ S, normal a z x = 1) (y) (hy : y ∈ convexHull ℝ S) :
    1 ≤ normal a y x := by
  let f := dotProductEquiv ℝ (Fin d) (Fin.tail x)
  let r := 1 - x 0 + f a
  have iff (z) : 1 ≤ normal a z x ↔ r ≤ f z := by
    change 1 ≤ normal a z x ↔ 1 - x 0 + Fin.tail x ⬝ᵥ a ≤ Fin.tail x ⬝ᵥ z
    rw [eval_normal,dotProduct_comm,dotProduct_sub]
    constructor <;> intro he <;> linarith
  refine (iff y).mpr (convexHull_min ?_ (convex_halfSpace_ge f.isLinear r) hy)
  exact fun z hz => (iff _).mp (h z hz).ge

theorem interior_strict {x : V d} (h : ∀ i, normal (v o) (v i) x ≤ 1)
    (hx : x 0 < 1) (y) (hy : y ∈ interior (convexHull ℝ (Set.range v))) :
    normal (v o) y x < 1 := by
  have hc : Continuous (fun t : ℝ => y + t • (y - v o)) := by fun_prop
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • (y - v o) ∈ convexHull ℝ (Set.range v) :=
    hc.continuousWithinAt.preimage_mem_nhdsWithin
      (mem_interior_iff_mem_nhds.mp (by simpa))
  obtain ⟨t,ht,hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hn).exists
  have hu := upper_hull h _ hm
  rw [eval_normal,add_sub_right_comm,add_dotProduct,smul_dotProduct,smul_eq_mul] at hu
  rw [eval_normal]
  by_contra! hn
  have hp : 0 < (y-v o) ⬝ᵥ Fin.tail x := by linarith
  linarith [mul_pos ht hp]

end AlgebraicLifting.HStar.Cap
