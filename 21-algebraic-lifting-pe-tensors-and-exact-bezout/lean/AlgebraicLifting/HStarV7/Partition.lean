import AlgebraicLifting.HStarV7.Chosen

/-! Changing the perturbation leaves the restricted numerator unchanged.
On common faces the coordinates at every shared ray agree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

open Filter Topology
open scoped Classical

namespace Mesh

variable {α ι : Type} [Fintype ι] {A : (α → ℝ) →ₗ[ℝ] Space ι}
    {M : (ι → ℤ) → Prop} (T : Mesh A M) {q p : Space ι}

def generic (q : Space ι) := ∀ x i, (T.F x).coord q i ≠ 0

def direction (q : Space ι) := q ∈ interior (cone A) ∧ 0 < q.1 ∧ T.generic q

def label (x : T.X) : T.J x → Prop := M ∘ (T.F x).vertices

def mass (q : Space ι) (k : ℕ) := ∑ x, special (T.F x) (T.label x) q k

def permitted (p : Space ι) :=
  ∃ x, 0 ≤ (T.F x).coord p ∧ admissible (T.label x) ((T.F x).coord p)

theorem localize {x : T.X} (hp : 0 ≤ (T.F x).coord p)
    (h : T.permitted p) : admissible (T.label x) ((T.F x).coord p) := by
  intro i hi
  rcases (show 0 ≤ (T.F x).coord p i from hp i).eq_or_lt with hz|hz
  · exact ⟨0,by rw [←hz,Int.cast_zero]⟩
  obtain ⟨y,hy,ha⟩ := h
  obtain ⟨j,hj,he⟩ := transfer hy (T.common y x p hy hp) hz
  rw [←he]
  apply ha
  change M ((T.F y).vertices j)
  rw [hj]
  exact hi

def assigned (x : T.X) (q p : Space ι) : Prop :=
  ∀ i, side ((T.F x).coord q i) ((T.F x).coord p i)

theorem assigned_strict {x : T.X} (h : T.assigned x q p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < (T.F x).coord (p + r • q) i := by
  apply eventually_all.mpr
  intro i
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨hi,hs⟩ := h i
  rcases hi.eq_or_lt with hz | hp
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_pos_of_nonneg_of_pos hi (mul_pos hr (hs hz.symm))
  have hc : Continuous (fun r : ℝ => (T.F x).coord p i + r * (T.F x).coord q i) :=
    by fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (show 0 < (T.F x).coord p i + 0 * (T.F x).coord q i by simpa using hp))

theorem assigned_unique {x y : T.X} (hx : T.assigned x q p) (hy : T.assigned y q p) :
    x = y := by
  obtain ⟨_,hx',hy'⟩ := ((T.assigned_strict hx).and (T.assigned_strict hy)).exists
  exact T.strict _ _ _ hx' hy'

theorem assigned_iff (hq : T.direction q) (hp₀ : 0 ≤ p.1) :
    p ∈ cone A ↔ ∃ x : T.X, T.assigned x q p := by
  refine ⟨fun hp => ?_,fun ⟨x,h⟩ => T.inside x _ (fun i => (h i).1)⟩
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ x : T.X, ∀ i, 0 ≤ (T.F x).coord (p + r • q) i := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact T.cover _ (cone_interior_add hq.1 hp hr)
      (add_pos_of_nonneg_of_pos hp₀ (mul_pos hr hq.2.1))
  obtain ⟨x,hx⟩ := frequently_exists.mp h.frequently
  refine ⟨x,fun i => ?_⟩
  have hm : ∃ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ (T.F x).coord p i + r * (T.F x).coord q i :=
    hx.mono (fun r hr => by simpa only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] using (hr i))
  have ht : Tendsto (fun r : ℝ => (T.F x).coord p i + r * (T.F x).coord q i)
      (𝓝[>] 0) (𝓝 ((T.F x).coord p i)) := by
    simpa using ((show Continuous (fun r : ℝ => (T.F x).coord p i + r * (T.F x).coord q i)
      by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ⟨isClosed_Ici.mem_of_frequently_of_tendsto hm ht,fun hz => ?_⟩
  obtain ⟨r,hr,hr'⟩ := (hm.and_eventually self_mem_nhdsWithin).exists
  rw [hz,zero_add] at hr
  exact (nonneg_of_mul_nonneg_right hr (show 0 < r from hr')).lt_of_ne
    (hq.2.2 x i).symm

def points (t : ℕ) := {p : Grid ι // p.1 = t ∧ T.permitted (castGrid p)}

theorem point_count (hq : T.direction q) (t : ℕ) :
    Nat.card (T.points t) = ∑ x, Nat.card (chosenSlice (T.F x) (T.label x) q t) := by
  let S (x : T.X) := chosenSlice (T.F x) (T.label x) q t
  let _ : ∀ x, Finite (S x) := fun x => by
    let _ : Finite ((T.F x).Slice ((T.F x).coord q) t) :=
      Finite.of_equiv _ ((T.F x).split (hq.2.2 x) t).some
    unfold S chosenSlice
    infer_instance
  let f : (Σ x, S x) → T.points t := fun ⟨x,y⟩ =>
    ⟨y.val.val,y.val.property.1,x,fun i => (y.val.property.2 i).1,y.property⟩
  rw [← Nat.card_sigma (β := S)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨x,y⟩ ⟨u,z⟩ he
    have hyz : y.val.val = z.val.val := congrArg Subtype.val he
    have hx : T.assigned x q (castGrid y.val.val) := y.val.property.2
    rw [hyz] at hx
    obtain rfl := T.assigned_unique (y := u) hx z.val.property.2
    rw [show y = z from Subtype.ext (Subtype.ext hyz)]
  rintro ⟨p,ht,hp⟩
  have hc : castGrid p ∈ cone A := by
    obtain ⟨x,hx,_⟩ := hp
    exact T.inside x _ hx
  have hh : 0 ≤ (castGrid p).1 := by
    change 0 ≤ (p.1 : ℝ)
    rw [ht]
    positivity
  obtain ⟨x,hx⟩ := (T.assigned_iff hq hh).mp hc
  exact ⟨⟨x,⟨⟨p,ht,hx⟩,T.localize (fun i => (hx i).1) hp⟩⟩,rfl⟩

def selected (q : Space ι) := ∑ x, chosenPoly (T.F x) (T.label x) q

theorem selected_coeff (q : Space ι) (k : ℕ) :
    (T.selected q).coeff k = (T.mass q k : ℝ) := by
  simp only [selected,finsetSum_coeff,mass,chosen_coeff,Nat.cast_sum]

theorem selected_series (hq : T.direction q) :
    PowerSeries.mk (fun t => (Nat.card (T.points t) : ℝ)) *
      (1 - PowerSeries.X) ^ (Fintype.card ι + 1) = (T.selected q : PowerSeries ℝ) := by
  let S (x : T.X) := PowerSeries.mk fun t =>
    (Nat.card (chosenSlice (T.F x) (T.label x) q t) : ℝ)
  have he : PowerSeries.mk (fun t => (Nat.card (T.points t) : ℝ)) = ∑ x, S x := by
    ext t
    rw [PowerSeries.coeff_mk,T.point_count hq t,Nat.cast_sum,map_sum]
    exact sum_congr rfl fun _ _ => by rw [show S = _ from rfl,PowerSeries.coeff_mk]
  rw [he,sum_mul]
  change _ = Polynomial.coeToPowerSeries.ringHom (∑ x, chosenPoly (T.F x) (T.label x) q)
  rw [map_sum]
  exact sum_congr rfl fun x _ => chosen_series _ _ (hq.2.2 x)

theorem mass_independent (hq : T.direction q) (hp : T.direction p) (k : ℕ) :
    T.mass q k = T.mass p k := by
  have h := congrArg (PowerSeries.coeff k) ((T.selected_series hq).symm.trans
    (T.selected_series hp))
  rw [Polynomial.coeff_coe,Polynomial.coeff_coe,T.selected_coeff,T.selected_coeff] at h
  exact_mod_cast h

section Full
variable [Fintype α] {v : α → ι → ℤ} {o : α} (T : Mesh (liftMap (embedZ ∘ v)) M)
    (ho : embedZ (v o) ∈ interior (convexHull ℝ (Set.range (embedZ ∘ v))))

theorem mesh_count (o : α) (hq : T.direction q) (t : ℕ) :
    count (convexHull ℝ (Set.range (embedZ ∘ v))) t =
      ∑ x : T.X, Nat.card ((T.F x).Slice ((T.F x).coord q) t) := by
  let S := convexHull ℝ (Set.range (embedZ ∘ v))
  let D (x : T.X) := (T.F x).Slice ((T.F x).coord q) t
  let _ : ∀ x, Finite (D x) := fun x =>
    Finite.of_equiv _ ((T.F x).split (hq.2.2 x) t).some
  have hs (z : ι → ℤ) :
      embedZ z ∈ (t : ℝ) • S ↔ ∃ x : T.X, T.assigned x q (t,embedZ z) :=
    (cone_slice (embedZ ∘ v) (Nat.cast_nonneg t) ⟨_,o,rfl⟩ (embedZ z)).symm.trans
      (T.assigned_iff hq (Nat.cast_nonneg t))
  have ht {y : Grid (ι)} (hy : y.1 = (t : ℤ)) : castGrid y = ((t : ℝ),embedZ y.2) :=
    Prod.ext (by change (y.1 : ℝ) = t; rw [hy,Int.cast_natCast]) rfl
  let f : (Σ x, D x) → {z : ι → ℤ // embedZ z ∈ (t : ℝ) • S} := fun ⟨x,y⟩ =>
    ⟨y.val.2,(hs _).mpr ⟨x,by rw [← ht y.property.1]; exact y.property.2⟩⟩
  rw [← Nat.card_sigma (β := D)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨x,y⟩ ⟨u,z⟩ he
    have hyz : y.val = z.val :=
      Prod.ext (y.property.1.trans z.property.1.symm) (congrArg Subtype.val he)
    have hx : T.assigned x q (castGrid y.val) := y.property.2
    rw [hyz] at hx
    have hxu := T.assigned_unique (y := u) hx z.property.2
    subst u
    rw [show y = z from Subtype.ext hyz]
  rintro ⟨z,hz⟩
  obtain ⟨x,hx⟩ := (hs _).mp hz
  exact ⟨⟨x,⟨(t,z),rfl,by
    change T.assigned x q (castGrid ((t : ℤ),z))
    rw [ht rfl]
    exact hx⟩⟩,rfl⟩

include ho in
theorem mesh_numerator (hq : T.direction q) :
    hStar (convexHull ℝ (Set.range (embedZ ∘ v))) =
      ∑ x : T.X, (T.F x).numerator ((T.F x).coord q) := by
  apply identify (full_dim (convex_convexHull _ _) ⟨_,ho⟩)
  · let F (x : T.X) := PowerSeries.mk fun t =>
      (Nat.card ((T.F x).Slice ((T.F x).coord q) t) : ℝ)
    have he : series (convexHull ℝ (Set.range (embedZ ∘ v))) = ∑ x, F x := by
      ext t
      rw [series,PowerSeries.coeff_mk,T.mesh_count o hq,Nat.cast_sum,map_sum]
      exact sum_congr rfl fun _ _ => by rw [show F = _ from rfl,PowerSeries.coeff_mk]
    rw [he,sum_mul]
    change _ = Polynomial.coeToPowerSeries.ringHom _
    rw [map_sum]
    exact sum_congr rfl fun x _ => (T.F x).slice_series (hq.2.2 x)
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply (T.F x).numerator_degree
  by_contra! h
  have hh : (∑ i, (T.F x).coord q i) ≤ 0 := sum_nonpos fun i _ => h i
  rw [(T.F x).height] at hh
  exact hq.2.1.not_ge hh

include ho in
theorem mass_le (hq : T.direction q) (k : ℕ) :
    (T.mass q k : ℝ) ≤ (hStar (convexHull ℝ (Set.range (embedZ ∘ v)))).coeff k := by
  rw [mass,Nat.cast_sum,T.mesh_numerator ho hq,finsetSum_coeff]
  exact sum_le_sum fun _ _ => chosen_le _ _ _ _

end Full
end Mesh

end AlgebraicLifting.HStarV7
