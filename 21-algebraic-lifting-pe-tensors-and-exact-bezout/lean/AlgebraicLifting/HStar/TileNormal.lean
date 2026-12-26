import AlgebraicLifting.HStar.TileDual

/-! The upper vertices cover the interior directions. A transverse displacement can be chosen near the distinguished point. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open AlgebraicLifting.LogConcave LogConcave.Fan Filter Topology
variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {v : α → Fin d → ℝ} {o : α}

namespace Cap
variable (B : Cap v o) {x : V d}

/-- For an interior objective, a bottom constraint at a maximizer would
express an interior point as a convex combination of boundary points
sharing one supporting hyperplane. -/
theorem avoids_bottom (ho : v o ∈ interior (convexHull ℝ (Set.range v)))
    {p : Space (Fin d)} (hp : p ∈ interior (Ehrhart.cone (liftMap v))) (hpos : 0 < p.1)
    (hx : x ∈ (B.D.K B.h).extremePoints ℝ)
    (hm : ∀ y ∈ B.D.K B.h, tilt (v o) p y ≤ tilt (v o) p x) :
    B.D.L none x ≠ B.h none := by
  intro hnone
  let q := tilt (v o) p
  let b := q (B.dualRow x none)
  let T := (B.marks x).erase none
  let w := fun i => q (B.dualRow x i)
  let z := fun i : Option α => v (i.getD o)
  have he := B.tilt_sum hx p
  rw [ite_eq_left ((B.mem_marks _ _).mpr hnone)] at he
  let r := p + b • ((1 : ℝ),v o)
  have hb : 0 ≤ b := B.normal_coeff hx hm none
  have hr : 0 < r.1 := by simpa [r] using add_pos_of_pos_of_nonneg hpos hb
  have hri : r ∈ interior (Ehrhart.cone (liftMap v)) := by
    rcases hb.eq_or_lt with he'|h
    · simpa only [r,← he',zero_smul,add_zero] using hp
    have h' : (1,v o) ∈ interior (Ehrhart.cone (liftMap v)) := by
      rw [cone_open_slice v one_pos,one_smul]
      exact ho
    exact cone_interior_add h' (interior_subset hp) h
  have ht : r.1⁻¹ • r.2 ∈ interior (convexHull ℝ (Set.range v)) :=
    (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp ((cone_open_slice v hr r.2).mp hri)
  have hs : ∑ i ∈ T, w i = r.1 := by
    simpa only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,mul_one] using (congrArg Prod.fst he).symm
  have hz : ∑ i ∈ T, w i • z i = r.2 := by
    simpa only [Prod.snd_sum,Prod.smul_snd] using (congrArg Prod.snd he).symm
  apply Set.disjoint_left.mp (B.boundary x hx.1) _ ht
  rw [← hs,← hz]
  apply T.centerMass_mem_convexHull (fun i _ => B.normal_coeff hx hm i) (hs.symm ▸ hr)
  intro i hi
  obtain ⟨hi',hi⟩ := mem_erase.mp hi
  have hai := (B.mem_marks _ _).mp hi
  cases i with
  | none => exact (hi' rfl).elim
  | some j =>
    exact ⟨j,⟨hai,fun hj => B.separate j hj ⟨x,hx.1,hai,hnone⟩⟩,rfl⟩

theorem roof_cover (ho : v o ∈ interior (convexHull ℝ (Set.range v)))
    {p : Space (Fin d)} (hp : p ∈ interior (Ehrhart.cone (liftMap v))) (hpos : 0 < p.1) :
    ∃ x : B.roof, ∀ i : B.marks x.val, 0 ≤ tilt (v o) p (B.dualRow x.val i) := by
  obtain ⟨x,hx,hm⟩ := extreme_max (B.D.body B.mem).compact (B.D.body B.mem).ne (tilt (v o) p)
  exact ⟨⟨x,(B.mem_roof x).mpr ⟨hx,B.avoids_bottom ho hp hpos hx hm⟩⟩,
    fun i => B.normal_coeff hx hm i⟩

theorem bottom_open :
    ∀ᶠ p in 𝓝 ((1 : ℝ),v o), ∀ x ∈ (B.D.K B.h).extremePoints ℝ,
      B.D.L none x = B.h none → tilt (v o) p (B.dualRow x none) < 0 := by
  let X := (B.D.K B.h).extremePoints ℝ
  have hX : Finite X := Set.finite_coe_iff.mpr (finite_vertices _ _)
  have h : ∀ᶠ p in 𝓝 ((1 : ℝ),v o), ∀ x : X,
      B.D.L none x = B.h none → tilt (v o) p (B.dualRow x none) < 0 := by
    apply eventually_all.mpr
    intro x
    by_cases hx : B.D.L none x = B.h none
    · let f : Space (Fin d) →ₗ[ℝ] ℝ := (LinearMap.applyₗ (B.dualRow x none)).comp (tilt (v o))
      have hf : f (1,v o) < 0 := by
        change tilt (v o) (1,v o) (B.dualRow x none) < 0
        rw [B.tilt_center,LinearMap.neg_apply,B.dual_delta x.property hx]
        simp
      exact ((f.continuous_of_finiteDimensional.tendsto _).eventually
        (gt_mem_nhds hf)).mono (fun _ hp _ => hp)
    exact Eventually.of_forall fun _ he => (hx he).elim
  filter_upwards [h] with p hp x hx
  exact hp ⟨x,hx⟩

theorem generic_tilt (ho : v o ∈ interior (convexHull ℝ (Set.range v))) :
    ∃ p ∈ interior (Ehrhart.cone (liftMap v)), 0 < p.1 ∧ B.transverse (tilt (v o) p) ∧
      ∀ x ∈ (B.D.K B.h).extremePoints ℝ,
        B.D.L none x = B.h none → tilt (v o) p (B.dualRow x none) < 0 := by
  let T := {p : Space (Fin d) | p ∈ interior (Ehrhart.cone (liftMap v)) ∧
    0 < p.1 ∧ ∀ x ∈ (B.D.K B.h).extremePoints ℝ,
      B.D.L none x = B.h none → tilt (v o) p (B.dualRow x none) < 0}
  have hn : (interior T).Nonempty := by
    have hm : (1,v o) ∈ interior (Ehrhart.cone (liftMap v)) := by
      rw [cone_open_slice _ one_pos,one_smul]
      exact ho
    have he : {p : Space (Fin d) | 0 < p.1} ∈ 𝓝 (1,v o) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < 1 from one_pos)
    exact ⟨(1,v o),mem_interior_iff_mem_nhds.mpr
      (inter_mem (isOpen_interior.mem_nhds hm) (inter_mem he B.bottom_open))⟩
  let S := Σ x : B.roof, B.marks x.val
  let f (a : S) : Space (Fin d) →ₗ[ℝ] ℝ :=
    (LinearMap.applyₗ (B.dualRow a.1.val a.2.val)).comp (tilt (v o))
  obtain ⟨p,hp,hg⟩ := avoid_subspaces (fun a => (f a).ker) hn
  obtain ⟨hp',hpos,hb⟩ := interior_subset hp
  refine ⟨p,hp',hpos,?_,hb⟩
  intro x hx i hi h
  let a : S := ⟨⟨x,hx⟩,⟨i,(B.mem_marks _ _).mpr hi⟩⟩
  have hf : f a = 0 := LinearMap.ker_eq_top.mp (hg a h)
  have he (y : Space (Fin d)) : tilt (v o) y (B.dualRow x i) = 0 := by
    change f a y = 0
    rw [hf,LinearMap.zero_apply]
  obtain ⟨hx',hx''⟩ := (B.mem_roof _).mp hx
  cases i with
  | none => exact hx'' hi
  | some i =>
    have h' := he (1,v i)
    rw [B.tilt_point,B.dual_delta hx' hi,ite_eq_left rfl] at h'
    exact one_ne_zero h'

end Cap

end AlgebraicLifting.HStar
