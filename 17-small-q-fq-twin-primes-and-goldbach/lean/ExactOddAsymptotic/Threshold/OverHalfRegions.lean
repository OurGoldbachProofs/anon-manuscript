import ExactOddAsymptotic.Threshold.OverHalfEntropy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf
open Real
noncomputable section

def edge : ℝ := 71/189
def floorX : ℝ := 45/181
def capX : ℝ := 46/181
def room : ℝ := 135/362

def triangle (u v : ℝ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ 5*v+2*u ≤ 3

def wedge (p u v : ℝ) : Prop := p*v - (p-2)*u ≥ 1
def breach (u v : ℝ) : Prop := 14*u+8*v > 9 ∧ u+6*v > 3

theorem branchI (p u v : ℝ) :
    wedge p u v ↔ 1-u-v ≤ (p-1)*(v-u) := by unfold wedge; constructor <;> intro <;> linarith

theorem wedge_min {p u v : ℝ} (hp : 5 ≤ p) (ht : triangle u v) (hw : wedge p u v) :
    (p+2)/(3*p+2) ≤ v := by
  obtain ⟨_,_,h,_⟩ := ht
  unfold wedge at hw
  rw [div_le_iff₀ (by linarith : 0 < 3*p+2)]
  linarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sub_nonneg.mpr h)]

theorem largeCharCorner (p : ℝ) (hp : 11 ≤ p) :
    triangle (65/189) edge ∧ wedge p (65/189) edge ∧ ¬ breach (65/189) edge := by
  unfold triangle edge wedge breach
  refine ⟨by norm_num, by linarith, by norm_num⟩

theorem smallCharCorner {p u v : ℝ} (hp : 5 ≤ p) (ht : triangle u v)
    (hw : wedge p u v) (hu : 3/8 ≤ u) : 3/8 + 1/(4*p) ≤ v := by
  obtain ⟨_,huv,_,_⟩ := ht
  unfold wedge at hw
  rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < 4*p)]
  linarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sub_nonneg.mpr hu)]

theorem k4_margins (u v a ε : ℝ) (h : breach u v) (hl : (1-u)/2 ≤ a)
    (hr : a ≤ (1-u)-(u+v)/3 + ε) (he : 6*ε < 14*u+8*v-9) :
    2-u-3*v < a ∧ a < u+v-1/2 := by
  obtain ⟨_, hv⟩ := h
  constructor <;> linarith

theorem outer_digits : psi (65/189) edge < log 1058 := by
  have h := certificate 65 53 71 1058 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat, show (65:ℝ)+53+71 = 189 by norm_num] at h
  exact h

theorem pair_digits : psi (3/8) room < log 1058 := by
  have h := certificate 543 365 540 1058 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat, show (543:ℝ)+365+540 = 1448 by norm_num,
    show (543:ℝ)/1448 = 3/8 by norm_num, show (540:ℝ)/1448 = 135/362 by norm_num] at h
  exact h

theorem outer_budget {u v : ℝ} (ht : triangle u v) (hv : edge ≤ v) :
    psi u v < log 1058 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := ht
  apply lt_of_le_of_lt _ outer_digits
  unfold edge at *
  exact psi_mono (by norm_num) (by norm_num) (by linarith) hv (by linarith)

theorem pair_budget {v s : ℝ} (hv : 3/8 ≤ v) (hv' : v ≤ edge)
    (hs : 2*floorX ≤ s) (hs' : s ≤ 1-room) :
    psi v (1-s) < log 1058 := by
  apply lt_of_le_of_lt _ pair_digits
  unfold room floorX edge at *
  exact psi_mono (by norm_num) (by norm_num) hv (by linarith) (by linarith)

theorem margins {q u v : ℝ} (hq : 1061 ≤ q) (hv : room ≤ v)
    (h : psi u v < log 1058) :
    exp (psi u v) < q ∧
    0 < room/2 * (log 1061 - log 1058) ∧
    room/2 * (log 1061 - log 1058) ≤ v/2 * (log q - psi u v) := by
  have e : 0 < room := by unfold room; norm_num
  have h₁ : log 1058 < log 1061 := log_lt_log (by norm_num) (by norm_num)
  have h₂ : log 1061 ≤ log q := log_le_log (by norm_num) hq
  have t : 0 < log 1061 - log 1058 := sub_pos.mpr h₁
  refine ⟨?_, by positivity, ?_⟩
  · have r := exp_lt_exp.mpr (h.trans_le (h₁.le.trans h₂))
    rwa [exp_log (by linarith : 0 < q)] at r
  · exact mul_le_mul (by linarith) (by linarith) t.le (by linarith)

theorem strip_geometry {v : ℝ} (h : 3/8 ≤ v) (h' : v ≤ edge) :
    floorX < (1+v)/4 ∧ floorX + 2*v < 1 ∧
    6/25 < floorX ∧ capX = 1-3*floorX ∧ capX < 1/3 ∧
    1/3 < room ∧ 1-room = (1+capX)/2 := by
  unfold edge floorX capX room at *
  constructor
  · linarith
  constructor
  · linarith
  norm_num

theorem compression (u v : ℝ) :
    (u-1/3)*(v-1/3) - ((u-1/3)/2)*(v-1/3) - ((v-1/3)/2)*(u-1/3) = 0 := by ring

end
end ExactOddAsymptotic.Threshold.OverHalf
