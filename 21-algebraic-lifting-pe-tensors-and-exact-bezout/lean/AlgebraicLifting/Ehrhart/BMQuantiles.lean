import AlgebraicLifting.Ehrhart.BMRadius

/-! Parametrize cuts of a body of volume one by the root of their volume. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Ehrhart
namespace Brunn
open MeasureTheory Set Filter Topology
open scoped Pointwise
variable {ι : Type} [Fintype ι]
variable {P Q : Set (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] ℝ}

def Quantile (L : (ι → ℝ) →L[ℝ] ℝ) (P : Set (ι → ℝ)) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, mass L P (u t) = t ^ Fintype.card ι

variable [Nonempty ι] {u v : ℝ → ℝ} {x y t : ℝ}

theorem power_lt_one (ι : Type) [Fintype ι] [Nonempty ι] (ht : t ∈ Ioo (0:ℝ) 1) :
    t ^ Fintype.card ι < 1 := by
  simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le (Fintype.card_ne_zero (α := ι))

theorem exists_quantile (p : IsCompact P) (hL : L ≠ 0) (hp : volume.real P = 1) :
    ∃ u, Quantile L P u := by
  have h (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : ∃ r, mass L P r = t ^ Fintype.card ι :=
    mass_exists p hL (pow_nonneg ht.1.le _) ((power_lt_one ι ht).le.trans_eq hp.symm)
  exact ⟨fun t => if ht : t ∈ Ioo (0:ℝ) 1 then (h t ht).choose else 0,
    fun t ht => by simpa only [ht,↓reduceDIte] using (h t ht).choose_spec⟩

omit [Nonempty ι] in
theorem Quantile.lower_ne (hu : Quantile L P u) (ht : t ∈ Ioo (0:ℝ) 1) :
    (lower L P (u t)).Nonempty :=
  nonempty ((pow_pos ht.1 _).trans_eq (hu t ht).symm)

omit [Nonempty ι] in
theorem Quantile.upper_volume (hu : Quantile L P u) (p : IsCompact P) (hL : L ≠ 0)
    (hp : volume.real P = 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    volume.real (upper L P (u t)) = 1 - t ^ Fintype.card ι := by
  have h := split p hL (u t)
  rw [hu t ht,hp] at h
  linarith

theorem Quantile.monotone (hu : Quantile L P u) (p : IsCompact P) :
    MonotoneOn u (Ioo 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h|h
  · exact (congrArg u h).le
  by_contra! he
  have hh := mass_mono p L he.le
  rw [hu x hx,hu y hy] at hh
  exact (pow_lt_pow_left₀ h hx.1.le Fintype.card_ne_zero).not_ge hh

theorem Quantile.le_iff (hu : Quantile L P u) (p : IsCompact P) (cp : Convex ℝ P)
    (hp : volume.real P = 1) (ht : t ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    u t ≤ s ↔ t ^ Fintype.card ι ≤ mass L P s := by
  rw [← hu t ht]
  refine ⟨fun h => mass_mono p L h,fun h => ?_⟩
  by_contra! he
  have hne : (lower L P s).Nonempty := nonempty
    (((pow_pos ht.1 _).trans_eq (hu t ht).symm).trans_le h)
  have hm : mass L P s < volume.real P := by
    rw [hp]
    apply lt_of_le_of_lt (mass_mono p L he.le)
    rw [hu t ht]
    exact power_lt_one ι ht
  exact (mass_strict p cp he hne hm).not_ge h

/-- A strict enlargement of a proper cut reaches a strictly larger quantile. -/
theorem Quantile.move (hu : Quantile L P u) (p : IsCompact P) (cp : Convex ℝ P)
    (hp : volume.real P = 1) (ht : t ∈ Ioo (0:ℝ) 1) {s : ℝ} (hs : u t < s) :
    ∃ r ∈ Ioo t 1, u r ≤ s := by
  have hm := mass_strict p cp hs (hu.lower_ne ht)
    (by rw [hp,hu t ht]; exact power_lt_one ι ht)
  rw [hu t ht] at hm
  have H : ∀ᶠ r : ℝ in 𝓝[>] t, r ^ Fintype.card ι < mass L P s ∧ r < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ((continuous_pow _).continuousAt.eventually_lt continuousAt_const hm).and
      (eventually_lt_nhds ht.2)
  obtain ⟨r,⟨hr,hr'⟩,htr⟩ := (H.and (show ∀ᶠ r : ℝ in 𝓝[>] t, t < r from
    self_mem_nhdsWithin)).exists
  exact ⟨r,⟨htr,hr'⟩,(hu.le_iff p cp hp ⟨ht.1.trans htr,hr'⟩ s).mpr hr.le⟩

omit [Nonempty ι] [Fintype ι] in
theorem lower_add (L : (ι → ℝ) →L[ℝ] ℝ) (P Q : Set (ι → ℝ)) (s t : ℝ) :
    lower L P s + lower L Q t ⊆ lower L (P + Q) (s + t) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  refine ⟨add_mem_add hx.1 hy.1,?_⟩
  change L (x+y) ≤ s+t
  rw [map_add]
  exact add_le_add hx.2 hy.2

omit [Nonempty ι] [Fintype ι] in
theorem upper_add (L : (ι → ℝ) →L[ℝ] ℝ) (P Q : Set (ι → ℝ)) (s t : ℝ) :
    upper L P s + upper L Q t ⊆ upper L (P + Q) (s + t) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  refine ⟨add_mem_add hx.1 hy.1,?_⟩
  change s+t ≤ L (x+y)
  rw [map_add]
  exact add_le_add hx.2 hy.2

theorem lower_bound (p : IsCompact P) (q : IsCompact Q)
    (hu : Quantile L P u) (hv : Quantile L Q v)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    (x+y) ^ Fintype.card ι ≤ mass L (P + Q) (u x + v y) := by
  have H := radius_sum_subset (compact_lower p L _) (compact_lower q L _)
    (hu.lower_ne hx) (hv.lower_ne hy) (compact_lower (p.add q) L _) (lower_add L P Q _ _)
  rw [radius_eq hx.1.le (hu x hx),radius_eq hy.1.le (hv y hy)] at H
  exact (radius_le_iff (add_pos hx.1 hy.1).le).mp H

theorem upper_bound (p : IsCompact P) (q : IsCompact Q) (hL : L ≠ 0)
    (hp : volume.real P = 1) (hq : volume.real Q = 1)
    (hu : Quantile L P u) (hv : Quantile L Q v) (ht : t ∈ Ioo (0:ℝ) 1) :
    2 ^ Fintype.card ι * (1 - t ^ Fintype.card ι) ≤
      volume.real (upper L (P + Q) (u t + v t)) := by
  have a := hu.upper_volume p hL hp ht
  have b := hv.upper_volume q hL hq ht
  have h := sub_pos.mpr (power_lt_one ι ht)
  have H := radius_sum_subset (compact_upper p L _) (compact_upper q L _)
    (nonempty (h.trans_eq a.symm)) (nonempty (h.trans_eq b.symm))
    (compact_upper (p.add q) L _) (upper_add L P Q _ _)
  rw [radius,radius,a,b,← two_mul] at H
  have K := (radius_le_iff (by positivity)).mp H
  rwa [mul_pow,Real.rpow_inv_natCast_pow h.le Fintype.card_ne_zero] at K

/-- Matching volume fractions exhaust the sum on both sides of the cutting plane.
Unmatched lower cuts cannot have smaller combined height at the same mean root. -/
theorem midpoint (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P) (cq : Convex ℝ Q)
    (hL : L ≠ 0) (hp : volume.real P = 1) (hq : volume.real Q = 1)
    (hs : radius (P + Q) = 2) (hu : Quantile L P u) (hv : Quantile L Q v)
    (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (he : x+y = 2*t) : u t + v t ≤ u x + v y := by
  have H : volume.real (P + Q) = 2 ^ Fintype.card ι := by rw [← radius_pow (P+Q),hs]
  have hlo := lower_bound p q hu hv hx hy
  rw [he,mul_pow] at hlo
  have hhi := upper_bound p q hL hp hq hu hv ht
  have hcut : mass L (P+Q) (u t+v t) ≤ 2 ^ Fintype.card ι * t ^ Fintype.card ι := by
    linarith only [split (p.add q) hL (u t+v t),H,hhi]
  by_contra! h
  have hne := ((hu.lower_ne hx).add (hv.lower_ne hy)).mono (lower_add L P Q _ _)
  have hm : mass L (P+Q) (u x+v y) < volume.real (P+Q) := by
    rw [H]
    exact ((mass_mono (p.add q) L h.le).trans hcut).trans_lt
      (mul_lt_of_lt_one_right (by positivity) (power_lt_one ι ht))
  exact (mass_strict (p.add q) (cp.add cq) h hne hm).not_ge (hcut.trans hlo)

end Brunn
end AlgebraicLifting.Ehrhart
