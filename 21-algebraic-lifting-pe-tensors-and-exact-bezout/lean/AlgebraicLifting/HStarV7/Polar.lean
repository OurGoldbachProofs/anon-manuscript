import AlgebraicLifting.HStarV7.Centres
import AlgebraicLifting.LogConcave.FanPolar

/-! Exposing a polar vertex by the sum of the contacting lattice points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise


open LogConcave LogConcave.Fan Filter Topology

variable {n : ℕ} {P : Set (V n)}

theorem finite_extremes (hp : IntegralHull P) : ((polar P).extremePoints ℝ).Finite := by
  obtain ⟨S,hs,rfl⟩ := hp
  let _ := (hs.image embedZ).fintype
  rw [polar_hull]
  exact finite_vertices _ _

theorem compact_polar (hp : IntegralHull P) (h0 : 0 ∈ interior P) :
    IsCompact (polar P) := by
  have hc : IsClosed (polar P) := by
    obtain ⟨S,_,rfl⟩ := hp
    rw [polar_hull]
    exact region_closed _ _
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let a := r/2
  have ha : 0 < a := by unfold a; positivity
  have hlt : a < r := by unfold a; linarith
  apply (isCompact_Icc (a := fun _ => -a⁻¹) (b := fun _ => a⁻¹)).of_isClosed_subset hc
  intro x hx
  constructor
  · intro j
    have e : x ⬝ᵥ (-Pi.single j a) ≤ 1 := hx _ (h (by
      rw [Metric.mem_ball,dist_zero_right,norm_neg,Pi.norm_single,Real.norm_of_nonneg ha.le]
      exact hlt))
    rw [dotProduct_neg,dotProduct_single,← neg_mul,← le_div_iff₀ ha,one_div] at e
    exact neg_le.mp e
  intro j
  have e : x ⬝ᵥ Pi.single j a ≤ 1 := hx _ (h (by
    rw [Metric.mem_ball,dist_zero_right,Pi.norm_single,Real.norm_of_nonneg ha.le]
    exact hlt))
  rwa [dotProduct_single,← le_div_iff₀ ha,one_div] at e

theorem extreme_inequalities (hp : IntegralHull P) (h0 : 0 ∈ interior P) (x : V n) :
    x ∈ P ↔ ∀ u ∈ (polar P).extremePoints ℝ, dot u x ≤ 1 := by
  refine ⟨fun hx _ hu => hu.1 _ hx,?_⟩
  intro hx
  by_contra hn
  have hc : IsCompact P := by obtain ⟨_,hv,rfl⟩ := hp; exact (hv.image _).isCompact_convexHull _
  have hv : Convex ℝ P := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_closed_point hv hc.isClosed hn
  have hr0 := hf 0 (interior_subset h0)
  rw [map_zero] at hr0
  obtain ⟨u,hu⟩ := (dotProductEquiv ℝ (Fin (n+1))).surjective (r⁻¹ • f.toLinearMap)
  have he (y : V n) : dot u y = r⁻¹ * f y := by
    rw [dot,hu,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have h : u ∈ polar P := by
    intro y hy
    rw [he,inv_mul_le_iff₀ hr0,mul_one]
    exact (hf y hy).le
  obtain ⟨v,hv',hm⟩ := extreme_max (compact_polar hp h0) ⟨u,h⟩ (dot x)
  have h' : dot x u ≤ 1 := (hm u h).trans ((dot_comm x v).le.trans (hx v hv'))
  rw [dot_comm,he,inv_mul_le_iff₀ hr0,mul_one] at h'
  exact hr.not_ge h'

theorem interior_of_strict (hp : IntegralHull P) (h0 : 0 ∈ interior P) {x : V n}
    (h : ∀ u ∈ (polar P).extremePoints ℝ, dot u x < 1) :
    x ∈ interior P := by
  let _ := (finite_extremes hp).fintype
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ y in 𝓝 x, ∀ u : (polar P).extremePoints ℝ, dot u.val y < 1 := by
    rw [eventually_all]
    exact fun u => (dot u.val).continuous_of_finiteDimensional.continuousAt.eventually_lt
      continuousAt_const (h _ u.property)
  exact he.mono fun y hy => (extreme_inequalities hp h0 y).mpr fun u hu => (hy ⟨u,hu⟩).le

/-- Active lattice vectors at an extreme point of the polar determine it uniquely. -/
theorem active_determines (hp : IntegralHull P) {u : V n}
    (hu : u ∈ (polar P).extremePoints ℝ) {v : V n}
    (h : ∀ z : Fin (n+1) → ℤ, embedZ z ∈ P → dot u (embedZ z) = 1 →
      dot v (embedZ z) = 1) : v = u := by
  obtain ⟨S,hs,rfl⟩ := hp
  let _ := (hs.image embedZ).fintype
  rw [polar_hull] at hu
  apply LinearMap.ker_eq_bot.mp (active_ker hu)
  funext j
  have e : dot j.val.val u = 1 := j.property
  change dot j.val.val v = dot j.val.val u
  rw [e,dot_comm]
  obtain ⟨z,hz,hz'⟩ := j.val.property
  rw [← hz'] at e ⊢
  exact h z (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hz)) ((dot_comm _ _).trans e)

theorem contact (hp : IntegralHull P) {u : V n} (hu : u ∈ (polar P).extremePoints ℝ) :
    ∃ z : Fin (n+1) → ℤ, embedZ z ∈ P ∧ dot u (embedZ z) = 1 := by
  by_contra! h
  have e (v : V n) : v = u :=
    active_determines hp hu fun z hz he => False.elim (h z hz he)
  exact (zero_ne_one : (0 : V n) ≠ 1) ((e 0).trans (e 1).symm)

/-- An integral point in the relative interior of a dilated facet. -/
theorem exposing_sum (hp : IntegralHull P) {u : V n} (hu : u ∈ (polar P).extremePoints ℝ) :
    ∃ (k : ℕ) (z : Fin (n+1) → ℤ), dot u (embedZ z) = k ∧
      ∀ v ∈ polar P, v ≠ u → dot v (embedZ z) < k := by
  classical
  have hc : IsCompact P := by obtain ⟨_,hv,rfl⟩ := hp; exact (hv.image _).isCompact_convexHull _
  let T := {z : Fin (n+1) → ℤ | embedZ z ∈ P ∧ dot u (embedZ z) = 1}
  have ht : T.Finite := (grid_finite hc).subset fun _ hz => hz.1
  let S := ht.toFinset
  have hs (z) : z ∈ S ↔ embedZ z ∈ P ∧ dot u (embedZ z) = 1 := ht.mem_toFinset
  have he : embedZ (∑ z ∈ S, z) = ∑ z ∈ S, embedZ z := by
    ext i
    simp [embedGrid]
  refine ⟨S.card,∑ z ∈ S, z,?_,?_⟩
  · rw [he,map_sum,sum_congr rfl (g := fun _ => (1 : ℝ)) (fun z hz => ((hs z).mp hz).2)]
    simp
  intro v hv hne
  rw [he,map_sum]
  have hh : ∃ z ∈ S, dot v (embedZ z) < 1 := by
    by_contra! h
    apply hne
    exact active_determines hp hu fun z hz h₁ =>
      le_antisymm (hv _ hz) (h z ((hs z).mpr ⟨hz,h₁⟩))
  simpa using sum_lt_sum (fun z hz => hv _ ((hs z).mp hz).1) hh

end AlgebraicLifting.HStarV7
