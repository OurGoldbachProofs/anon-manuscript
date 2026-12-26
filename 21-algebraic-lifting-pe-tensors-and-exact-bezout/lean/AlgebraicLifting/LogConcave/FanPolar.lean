import AlgebraicLifting.LogConcave.FanVertex

/-! Finite irredundant halfspace representations by polar duality. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

/-- A finite convex hull containing the coordinate cross-polytope. -/
structure Enclosed (P : Set (V n)) : Prop where
  poly : ∃ S : Set (V n), S.Finite ∧ convexHull ℝ S = P
  zero : 0 ∈ P
  pos : ∀ j, Pi.single j 1 ∈ P
  neg : ∀ j, -Pi.single j 1 ∈ P

theorem Enclosed.body {P : Set (V n)} (hP : Enclosed P) : Body P := by
  obtain ⟨S,hs,he⟩ := hP.poly
  exact ⟨he ▸ hs.isCompact_convexHull ℝ,he ▸ convex_convexHull ℝ S,0,hP.zero⟩

def dot (x : V n) : U n := dotProductEquiv ℝ _ x

theorem dot_comm (u v : V n) : dot u v = dot v u := dotProduct_comm u v

def polar (P : Set (V n)) := {u : V n | ∀ v ∈ P, dot u v ≤ 1}

theorem polar_hull (S : Set (V n)) :
    polar (convexHull ℝ S) = region (fun a : S => dot a.val) 1 := by
  ext u
  constructor
  · intro h a
    rw [dot_comm]
    exact h _ (subset_convexHull ℝ S a.property)
  intro h v hv
  apply convexHull_min (t := {z | dot u z ≤ 1}) _ (convex_halfSpace_le (dot u).isLinear _) hv
  intro z hz
  exact (dot_comm _ _).le.trans (h ⟨z,hz⟩)

theorem polar_compact {P : Set (V n)} (hP : Enclosed P) : IsCompact (polar P) := by
  have hc : IsClosed (polar P) := by
    obtain ⟨S,_,he⟩ := hP.poly
    rw [← he,polar_hull]
    exact region_closed _ _
  apply (isCompact_Icc (a := (-1 : V n)) (b := 1)).of_isClosed_subset hc
  intro x hx
  constructor
  · intro j
    have h : x ⬝ᵥ (-Pi.single j 1) ≤ 1 := hx _ (hP.neg j)
    rw [dotProduct_neg,dotProduct_single_one] at h
    exact neg_le.mp h
  intro j
  have h : x ⬝ᵥ Pi.single j 1 ≤ 1 := hx _ (hP.pos j)
  rw [dotProduct_single_one] at h
  exact h

theorem polar_finite {P : Set (V n)} (hP : Enclosed P) :
    ((polar P).extremePoints ℝ).Finite := by
  obtain ⟨S,hs,he⟩ := hP.poly
  let _ := hs.fintype
  rw [← he,polar_hull]
  exact finite_vertices _ _

theorem finite_inequalities {P : Set (V n)} (hP : Enclosed P) :
    ∃ (σ : Type) (_ : Fintype σ) (L : σ → U n), region L 1 = P := by
  let σ := ↥((polar P).extremePoints ℝ)
  let L : σ → U n := fun i => dot i.val
  refine ⟨σ,(polar_finite hP).fintype,L,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_contra hn
    obtain ⟨f,r,hf,hr⟩ :=
      geometric_hahn_banach_closed_point hP.body.convex hP.body.compact.isClosed hn
    have hr0 := hf 0 hP.zero
    rw [map_zero] at hr0
    obtain ⟨u,hu⟩ := (dotProductEquiv ℝ (Fin (n+1))).surjective (r⁻¹ • f.toLinearMap)
    have he (y : V n) : dot u y = r⁻¹ * f y := by
      rw [dot,hu,LinearMap.smul_apply,smul_eq_mul]
      rfl
    have hp : u ∈ polar P := by
      intro y hy
      rw [he, inv_mul_le_iff₀ hr0,mul_one]
      exact (hf y hy).le
    obtain ⟨v,hv,hm⟩ := extreme_max (polar_compact hP) ⟨u,hp⟩ (dot x)
    have h : dot x u ≤ 1 := (hm u hp).trans ((dot_comm x v).le.trans (hx ⟨v,hv⟩))
    rw [dot_comm,he,inv_mul_le_iff₀ hr0,mul_one] at h
    exact hr.not_ge h
  intro x hx i
  exact i.property.1 x hx

def Essential (L : ρ → U n) (h : ρ → ℝ) : Prop :=
  ∀ i, ∃ u, h i < L i u ∧ ∀ j, j ≠ i → L j u < h j

theorem reduce_inequalities [Fintype ρ] (L : ρ → U n) :
    ∃ (σ : Type) (_ : Fintype σ) (M : σ → U n), region M 1 = region L 1 ∧ Essential M 1 := by
  classical
  let K (S : Set ρ) := {x : V n | ∀ i ∈ S, L i x ≤ 1}
  let good := {S | K S ⊆ region L 1}
  have hu : Set.univ ∈ good := fun _ h i => h i (Set.mem_univ _)
  obtain ⟨A,hA,hmin⟩ := good.toFinite.exists_minimal ⟨_,hu⟩
  refine ⟨A,inferInstance,fun i => L i.val,Set.Subset.antisymm ?_ ?_,?_⟩
  · exact fun x hx => hA (show x ∈ K A from fun i hi => hx ⟨i,hi⟩)
  · exact fun _ hx i => hx i
  intro i
  have hb : ¬ K (A \ {i.val}) ⊆ region L 1 := by
    intro hg
    exact (hmin (show (A \ {i.val}) ∈ good from hg) Set.sdiff_subset i.property).2 rfl
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hb
  have h1 : 1 < L i x := by
    by_contra! hle
    apply hn
    apply hA
    intro j hj
    by_cases e : j = i.val
    · exact e ▸ hle
    exact hx _ ⟨hj,e⟩
  have hp := zero_lt_one.trans h1
  obtain ⟨t,ht,ht'⟩ := exists_between (inv_lt_one_of_one_lt₀ h1)
  have ht0 := (inv_pos.mpr hp).trans ht
  refine ⟨t • x,?_,fun j hj => ?_⟩
  · rw [map_smul,smul_eq_mul,Pi.one_apply]
    exact (inv_lt_iff_one_lt_mul₀ hp).mp ht
  rw [map_smul,smul_eq_mul,Pi.one_apply]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ht0.le
    (hx j ⟨j.property,fun he => hj (Subtype.ext he)⟩)) ht'

theorem presentation {P : Set (V n)} (hP : Enclosed P) :
    ∃ (σ : Type) (_ : Fintype σ) (M : σ → U n), region M 1 = P ∧ Essential M 1 := by
  obtain ⟨ρ,_,L,rfl⟩ := finite_inequalities hP
  exact reduce_inequalities L

end AlgebraicLifting.LogConcave.Fan
