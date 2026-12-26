import AlgebraicLifting.HStar.TileFrame

/-! A common infinitesimal displacement gives disjoint upper cells at every height. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open AlgebraicLifting.LogConcave LogConcave.Fan Filter Topology

namespace Cap
variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {v : α → Fin d → ℤ} {o : α}
    (B : Cap (embedZ ∘ v) o) {q p : Space (Fin d)}

def assigned (x : B.roof) (q p : Space (Fin d)) : Prop :=
  ∀ i, side ((B.tile x).coord q i) ((B.tile x).coord p i)

theorem assigned_strict {x : B.roof} (h : B.assigned x q p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < (B.tile x).coord (p + r • q) i := by
  apply eventually_all.mpr
  intro i
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨hi,hs⟩ := h i
  rcases hi.eq_or_lt with hz | hp
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_pos_of_nonneg_of_pos hi (mul_pos hr (hs hz.symm))
  have hc : Continuous (fun r : ℝ => (B.tile x).coord p i + r * (B.tile x).coord q i) :=
    by fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (show 0 < (B.tile x).coord p i + 0 * (B.tile x).coord q i by simpa using hp))

theorem assigned_unique {x y : B.roof} (hx : B.assigned x q p) (hy : B.assigned y q p) :
    x = y := by
  obtain ⟨_,hx',hy'⟩ := ((B.assigned_strict hx).and (B.assigned_strict hy)).exists
  exact B.tile_unique hx' hy'

theorem assigned_iff (ho : embedZ (v o) ∈ interior (convexHull ℝ (Set.range (embedZ ∘ v))))
    (hq : q ∈ interior (Ehrhart.cone (liftMap (embedZ ∘ v)))) (hq₀ : 0 < q.1)
    (hg : B.transverse (tilt (embedZ (v o)) q)) (hp₀ : 0 ≤ p.1) :
    p ∈ Ehrhart.cone (liftMap (embedZ ∘ v)) ↔ ∃ x : B.roof, B.assigned x q p := by
  refine ⟨fun hp => ?_,fun ⟨x,h⟩ => B.tile_contains x (fun i => (h i).1)⟩
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ x : B.roof, ∀ i, 0 ≤ (B.tile x).coord (p + r • q) i := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact B.tile_cover ho (cone_interior_add hq hp hr)
      (add_pos_of_nonneg_of_pos hp₀ (mul_pos hr hq₀))
  obtain ⟨x,hx⟩ := frequently_exists.mp h.frequently
  refine ⟨x,fun i => ?_⟩
  have hm : ∃ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ (B.tile x).coord p i + r * (B.tile x).coord q i :=
    hx.mono (fun r hr => by simpa only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] using (hr i))
  have ht : Tendsto (fun r : ℝ => (B.tile x).coord p i + r * (B.tile x).coord q i)
      (𝓝[>] 0) (𝓝 ((B.tile x).coord p i)) := by
    simpa using ((show Continuous (fun r : ℝ => (B.tile x).coord p i + r * (B.tile x).coord q i)
      by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ⟨isClosed_Ici.mem_of_frequently_of_tendsto hm ht,fun hz => ?_⟩
  obtain ⟨r,hr,hr'⟩ := (hm.and_eventually self_mem_nhdsWithin).exists
  rw [hz,zero_add] at hr
  exact (nonneg_of_mul_nonneg_right hr (show 0 < r from hr')).lt_of_ne
    (B.tile_nonzero x hg i).symm

theorem tile_count (ho : embedZ (v o) ∈ interior (convexHull ℝ (Set.range (embedZ ∘ v))))
    (hq : q ∈ interior (Ehrhart.cone (liftMap (embedZ ∘ v)))) (hq₀ : 0 < q.1)
    (hg : B.transverse (tilt (embedZ (v o)) q)) (t : ℕ) :
    count (convexHull ℝ (Set.range (embedZ ∘ v))) t =
      ∑ x : B.roof, Nat.card ((B.tile x).Slice ((B.tile x).coord q) t) := by
  let S := convexHull ℝ (Set.range (embedZ ∘ v))
  let T (x : B.roof) := (B.tile x).Slice ((B.tile x).coord q) t
  let _ : ∀ x, Finite (T x) := fun x =>
    Finite.of_equiv _ ((B.tile x).split (B.tile_nonzero x hg) t).some
  have hs (z : Fin d → ℤ) :
      embedZ z ∈ (t : ℝ) • S ↔ ∃ x : B.roof, B.assigned x q (t,embedZ z) :=
    (cone_slice (embedZ ∘ v) (Nat.cast_nonneg t) ⟨_,o,rfl⟩ (embedZ z)).symm.trans
      (B.assigned_iff ho hq hq₀ hg (Nat.cast_nonneg t))
  have ht {y : Grid (Fin d)} (hy : y.1 = (t : ℤ)) : castGrid y = ((t : ℝ),embedZ y.2) :=
    Prod.ext (by change (y.1 : ℝ) = t; rw [hy,Int.cast_natCast]) rfl
  let f : (Σ x, T x) → {z : Fin d → ℤ // embedZ z ∈ (t : ℝ) • S} := fun ⟨x,y⟩ =>
    ⟨y.val.2,(hs _).mpr ⟨x,by rw [← ht y.property.1]; exact y.property.2⟩⟩
  rw [← Nat.card_sigma (β := T)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨x,y⟩ ⟨u,z⟩ he
    have hyz : y.val = z.val :=
      Prod.ext (y.property.1.trans z.property.1.symm) (congrArg Subtype.val he)
    have hx : B.assigned x q (castGrid y.val) := y.property.2
    rw [hyz] at hx
    have hxu := B.assigned_unique (y := u) hx z.property.2
    subst u
    rw [show y = z from Subtype.ext hyz]
  rintro ⟨z,hz⟩
  obtain ⟨x,hx⟩ := (hs _).mp hz
  exact ⟨⟨x,⟨(t,z),rfl,by
    change B.assigned x q (castGrid ((t : ℤ),z))
    rw [ht rfl]
    exact hx⟩⟩,rfl⟩

theorem tile_numerator (ho : embedZ (v o) ∈ interior (convexHull ℝ (Set.range (embedZ ∘ v))))
    (hq : q ∈ interior (Ehrhart.cone (liftMap (embedZ ∘ v)))) (hq₀ : 0 < q.1)
    (hg : B.transverse (tilt (embedZ (v o)) q)) :
    hStar (convexHull ℝ (Set.range (embedZ ∘ v))) =
      ∑ x : B.roof, (B.tile x).numerator ((B.tile x).coord q) := by
  apply identify (full_dim (convex_convexHull _ _) ⟨_,ho⟩)
  · let F (x : B.roof) := PowerSeries.mk fun t =>
      (Nat.card ((B.tile x).Slice ((B.tile x).coord q) t) : ℝ)
    have he : series (convexHull ℝ (Set.range (embedZ ∘ v))) = ∑ x, F x := by
      ext t
      rw [series,PowerSeries.coeff_mk,B.tile_count ho hq hq₀ hg,Nat.cast_sum,map_sum]
      exact sum_congr rfl fun _ _ => by rw [show F = _ from rfl,PowerSeries.coeff_mk]
    rw [he,sum_mul]
    change _ = Polynomial.coeToPowerSeries.ringHom _
    rw [map_sum]
    exact sum_congr rfl fun x _ => (B.tile x).slice_series (B.tile_nonzero x hg)
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply (B.tile x).numerator_degree
  by_contra! h
  have hh : (∑ i, (B.tile x).coord q i) ≤ 0 := sum_nonpos fun i _ => h i
  rw [(B.tile x).height] at hh
  exact hq₀.not_ge hh

end Cap

end AlgebraicLifting.HStar
