import AlgebraicLifting.Ehrhart.BMMoment

/-! The equality case of additive Brunn–Minkowski in arbitrary positive dimension. -/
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

variable [Nonempty ι]

theorem scale_to_one (hp : 0 < volume.real P) : volume.real ((radius P)⁻¹ • P) = 1 := by
  rw [← radius_pow ((radius P)⁻¹ • P),radius_smul (inv_nonneg.mpr (radius_nonneg P)),
    inv_mul_cancel₀ (radius_pos hp).ne',one_pow]

/-- Take away the surplus copy of the larger summand. -/
theorem midpoint_of_le (p : IsCompact P) (q : IsCompact Q) (cq : Convex ℝ Q)
    (hp : volume.real P = 1) (hq : volume.real Q = 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : radius (a • P + b • Q) = a + b) : radius (P + Q) = 2 := by
  have pne := nonempty (show 0 < volume.real P by rw [hp]; norm_num)
  have qne := nonempty (show 0 < volume.real Q by rw [hq]; norm_num)
  have hd := sub_nonneg.mpr hab
  have k := radius_add ((p.add q).smul a) (q.smul (b-a)) (pne.add qne).smul_set qne.smul_set
  have e : a • (P + Q) + (b-a) • Q = a • P + b • Q := by
    rw [smul_add,add_assoc,← cq.add_smul ha.le hd,add_sub_cancel]
  rw [e,h,radius_smul ha.le,radius_smul hd,radius_one hq] at k
  have h' := radius_add p q pne qne
  rw [radius_one hp,radius_one hq] at h'
  refine le_antisymm (le_of_mul_le_mul_left ?_ ha) ?_ <;> linarith

theorem midpoint_of_weights (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P)
    (cq : Convex ℝ Q) (hp : volume.real P = 1) (hq : volume.real Q = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : radius (a • P + b • Q) = a + b) : radius (P + Q) = 2 := by
  rcases le_total a b with he|he
  · exact midpoint_of_le p q cq hp hq ha he h
  rw [add_comm] at h ⊢
  exact midpoint_of_le q p cp hq hp hb he (h.trans (add_comm a b))

theorem normalized_translation (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P)
    (cq : Convex ℝ Q) (hp : 0 < volume.real P) (hq : 0 < volume.real Q)
    (h : radius (P+Q) = radius P + radius Q) :
    ∃ z : ι → ℝ, (radius Q)⁻¹ • Q = z +ᵥ ((radius P)⁻¹ • P) := by
  have e := midpoint_of_weights (p.smul (radius P)⁻¹) (q.smul (radius Q)⁻¹)
    (cp.smul _) (cq.smul _) (scale_to_one hp) (scale_to_one hq) (radius_pos hp) (radius_pos hq)
    (by rw [smul_inv_smul₀ (radius_pos hp).ne',smul_inv_smul₀ (radius_pos hq).ne',h])
  exact ⟨_,unit_translation (p.smul _) (q.smul _) (cp.smul _) (cq.smul _)
    (scale_to_one hp) (scale_to_one hq) e⟩

theorem equality_homothety (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P)
    (cq : Convex ℝ Q) (hp : 0 < volume.real P) (hq : 0 < volume.real Q)
    (h : radius (P+Q) = radius P + radius Q) :
    ∃ z : ι → ℝ, Q = z +ᵥ ((radius Q / radius P) • P) := by
  obtain ⟨z,hz⟩ := normalized_translation p q cp cq hp hq h
  have he : z +ᵥ ((radius P)⁻¹ • P) = {z} + ((radius P)⁻¹ • P) := singleton_add.symm
  have hs := congrArg (fun S => radius Q • S) hz
  rw [smul_inv_smul₀ (radius_pos hq).ne',he,smul_add,smul_set_singleton,smul_smul,
    ← div_eq_mul_inv,singleton_add] at hs
  exact ⟨_,hs⟩

omit [Nonempty ι] in
theorem radius_translate (z : ι → ℝ) (P : Set (ι → ℝ)) :
    radius ({z} + P) = radius P := by
  have e : {z} + P = z +ᵥ P := singleton_add
  rw [radius,radius,e,Measure.real,Measure.real,measure_vadd]

theorem homothety_equality (cp : Convex ℝ P) {s : ℝ} (hs : 0 ≤ s) (z : ι → ℝ) :
    radius (P + (z +ᵥ (s • P))) = radius P + radius (z +ᵥ (s • P)) := by
  have e : z +ᵥ (s • P) = {z} + s • P := singleton_add.symm
  have he : P + s • P = (1+s) • P := by rw [cp.add_smul zero_le_one hs,one_smul]
  rw [e,add_left_comm,radius_translate,radius_translate,he,radius_smul (by positivity),
    radius_smul hs]
  ring

end Brunn

open Brunn MeasureTheory
open scoped Pointwise
variable {ι : Type} [Fintype ι] [Nonempty ι] {P Q : Set (ι → ℝ)}

/-- Positive volume and compact convexity suffice in every dimension.
The scale factor is necessarily the ratio of the two volume roots. -/
theorem brunn_minkowski_eq_iff (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P)
    (cq : Convex ℝ Q) (hp : 0 < volume.real P) (hq : 0 < volume.real Q) :
    volume.real (P + Q) ^ (1/(Fintype.card ι : ℝ)) =
      volume.real P ^ (1/(Fintype.card ι : ℝ)) + volume.real Q ^ (1/(Fintype.card ι : ℝ)) ↔
    ∃ s : ℝ, 0 < s ∧ ∃ z : ι → ℝ, Q = z +ᵥ (s • P) := by
  simp only [one_div]
  constructor
  · intro h
    exact ⟨_,div_pos (radius_pos hq) (radius_pos hp),equality_homothety p q cp cq hp hq h⟩
  rintro ⟨s,hs,z,rfl⟩
  exact homothety_equality cp hs.le z

end AlgebraicLifting.Ehrhart
