import Mathlib.Analysis.Convex.KreinMilman
import AlgebraicLifting.LogConcave.Chamber

/-! Active rows, vertices and feasible directions for a finite intersection of halfspaces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

abbrev V (n : ℕ) := Fin (n+1) → ℝ
abbrev U (n : ℕ) := V n →ₗ[ℝ] ℝ

variable {L : ρ → U n} {h : ρ → ℝ} {x : V n}

theorem region_closed (L : ρ → U n) (h : ρ → ℝ) : IsClosed (region L h) := by
  rw [region,Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le (L i).continuous_of_finiteDimensional continuous_const

theorem region_convex (L : ρ → U n) (h : ρ → ℝ) : Convex ℝ (region L h) := by
  rw [region,Set.ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_le (L i).isLinear _

theorem region_zero (L : ρ → U n) (hh : ∀ i, 0 < h i) : 0 ∈ region L h := by
  intro i
  rw [map_zero]
  exact (hh i).le

theorem region_scale (L : ρ → U n) (h : ρ → ℝ) {t : ℝ} (ht : 0 < t) :
    region L (t • h) = t • region L h := by
  ext x
  constructor
  · intro hx
    refine ⟨t⁻¹ • x,fun i => ?_,smul_inv_smul₀ ht.ne' x⟩
    rw [map_smul,smul_eq_mul, inv_mul_le_iff₀ ht]
    exact hx i
  rintro ⟨x,hx,rfl⟩ i
  rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx i) ht.le

theorem extreme_max {P : Set (V n)} (hp : IsCompact P) (hn : P.Nonempty) (u : U n) :
    ∃ x ∈ P.extremePoints ℝ, ∀ z ∈ P, u z ≤ u x := by
  obtain ⟨x,hx,hm⟩ := hp.exists_isMaxOn hn u.continuous_of_finiteDimensional.continuousOn
  have he : IsExposed ℝ P ({y ∈ P | ∀ z ∈ P, u z ≤ u y}) :=
    fun _ => ⟨LinearMap.toContinuousLinearMap u,rfl⟩
  obtain ⟨y,hy⟩ := (he.isCompact hp).extremePoints_nonempty ⟨x,hx,hm⟩
  exact ⟨y,he.isExtreme.extremePoints_subset_extremePoints hy,hy.1.2⟩

/-- The subsystem of equalities at a point. -/
def active (L : ρ → U n) (h : ρ → ℝ) (x : V n) : Set ρ := {i | L i x = h i}

def system (L : ρ → U n) (A : Set ρ) : V n →ₗ[ℝ] (A → ℝ) :=
  LinearMap.pi fun i : A => L i

def restrictTo (A : Set ρ) : (ρ → ℝ) →ₗ[ℝ] (A → ℝ) :=
  LinearMap.pi fun i : A => LinearMap.proj i.val

def candidate (L : ρ → U n) (A : Set ρ) : (ρ → ℝ) →ₗ[ℝ] V n :=
  (system L A).leftInverse.comp (restrictTo A)

variable [Finite ρ]

theorem feasible_direction (hx : x ∈ region L h) (v : V n)
    (hv : ∀ i ∈ active L h x, L i v ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ region L h := by
  change ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, L i (x + t • v) ≤ h i
  rw [eventually_all]
  intro i
  by_cases hi : L i x = h i
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [map_add,map_smul,smul_eq_mul,hi]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt (show 0 < t from ht)) (hv i hi))
  have hc : Continuous (fun t : ℝ => L i (x + t • v)) :=
    (L i).continuous_of_finiteDimensional.comp (continuous_const.add (continuous_id.smul continuous_const))
  have he := hc.continuousAt.eventually_lt (continuousAt_const (y := h i))
    (x₀ := (0 : ℝ)) (by simpa using lt_of_le_of_ne (hx i) hi)
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hu => hu.le

theorem active_ker (hx : x ∈ (region L h).extremePoints ℝ) :
    (system L (active L h x)).ker = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro v hv
  have he (i) (hi : i ∈ active L h x) : L i v = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) ⟨i,hi⟩
  have h₁ := feasible_direction hx.1 v (fun i hi => (he i hi).le)
  have h₂ := feasible_direction hx.1 (-v) (fun i hi => by rw [map_neg,he i hi,neg_zero])
  obtain ⟨t,ht,ha,hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h₁.and h₂)).exists
  rw [smul_neg,← sub_eq_add_neg] at hb
  have hu := (mem_extremePoints_iff_left.mp hx).2 _ ha _ hb (by
    simpa only [midpoint_add_sub] using midpoint_mem_openSegment (𝕜 := ℝ) (x + t • v) (x - t • v))
  exact (smul_eq_zero.mp (add_eq_left.mp hu)).resolve_left ht.ne'

theorem candidate_exact (hx : x ∈ (region L h).extremePoints ℝ) (k : ρ → ℝ)
    {y : V n} (hy : ∀ i ∈ active L h x, L i y = k i) :
    candidate L (active L h x) k = y := by
  have he : restrictTo (active L h x) k = system L (active L h x) y :=
    funext fun i => (hy i i.property).symm
  rw [candidate,LinearMap.comp_apply,he]
  exact LinearMap.leftInverse_apply_of_inj (active_ker hx) y

theorem candidate_self (hx : x ∈ (region L h).extremePoints ℝ) :
    candidate L (active L h x) h = x :=
  candidate_exact hx h fun _ hi => hi

theorem finite_vertices (L : ρ → U n) (h : ρ → ℝ) :
    ((region L h).extremePoints ℝ).Finite := by
  classical
  apply (Set.finite_range (fun A => candidate L A h)).subset
  exact fun x hx => ⟨_,candidate_self hx⟩

end AlgebraicLifting.LogConcave.Fan
