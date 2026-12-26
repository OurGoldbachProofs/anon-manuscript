import ExactOddAsymptotic.Threshold.OverHalfHooks
import ExactOddAsymptotic.Threshold.OverHalfInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf
open Real Polynomial
noncomputable section

abbrev Weight := List ℝ → ℝ

def band (v : ℝ) := 3/8 ≤ v ∧ v ≤ edge
def roomFor (q : ℝ) (region : ℝ → ℝ → Prop) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ u v : ℝ, region u v → η ≤ v / 2 * (log q - psi u v)

def bandPairs (v w : ℝ) : Prop :=
  band v ∧ 2*floorX ≤ 1-w ∧ 1-w ≤ 1-room

def outer (u v : ℝ) : Prop := triangle u v ∧ edge ≤ v

theorem pairRoom {q : ℝ} (hq : 1061 ≤ q) : roomFor q bandPairs := by
  have h : 0 < room := by unfold room; norm_num
  refine ⟨room/2 * (log 1061-log 1058), mul_pos (by positivity)
    (sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))), ?_⟩
  rintro v w ⟨⟨ha,hb⟩,hl,hr⟩
  have t := pair_budget ha hb hl hr
  rw [sub_sub_cancel] at t
  exact (margins hq (by linarith : room ≤ w) t).2.2

theorem outerRoom {q : ℝ} (hq : 1061 ≤ q) : roomFor q outer := by
  have h : 0 < room := by unfold room; norm_num
  refine ⟨room/2 * (log 1061-log 1058), mul_pos (by positivity)
    (sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))), ?_⟩
  rintro u v ⟨ht,hv⟩
  have e : room ≤ edge := by unfold room edge; norm_num
  exact (margins hq (e.trans hv) (outer_budget ht hv)).2.2

variable {K G : Type} [Field K] [Fintype K] [AddCommGroup G] [Module ℝ G]

/-- One orientation of the band, with values in a real vector space, e.g.
    discrepancy families modulo uniform negligible families. -/
structure RowInputs (mob : K[X] → ℤ) (L : Weight →ₗ[ℝ] G) : Prop where
  remove : ∀ f : Weight, (∀ xs, xs.sum = 1 → (∀ x ∈ xs, floorX ≤ x) → f xs = 0) → L f = 0
  constantTest : L (fun _ => 1) = 0
  halfTest : L N = 0
  smallUnsigned : L U = 0
  smallSigned : L Z = 0
  plain : SawinProgressionInput K mob →
    (∀ v, band v → muCost v < log (Fintype.card K)) → L mu = 0
  markedPair : SawinProgressionInput K mob →
    roomFor (Fintype.card K) bandPairs → L B₀ = 0

theorem row_zero {mob : K[X] → ℤ} (ap : SawinProgressionInput K mob)
    (hq : 1061 ≤ (Fintype.card K : ℝ)) {L : Weight →ₗ[ℝ] G}
    (A : RowInputs mob L) : L prime = 0 := by
  have hμ := A.plain ap (fun _ hv => (plain_budget hv.1 hv.2).trans_le
    (log_le_log (by norm_num) (by linarith)))
  have hb : L B = 0 := by
    have t := A.remove (B - B₀) (fun xs _ hx => sub_eq_zero.mpr (restricted_agrees xs hx))
    rw [map_sub, A.markedPair ap (pairRoom hq), sub_zero] at t
    exact t
  have he : residual = (12:ℝ) • prime -
      ((8:ℝ) • (fun _ : List ℝ => (1:ℝ)) - (4:ℝ) • mu - (4:ℝ) • N +
      (2:ℝ) • B - U - Z) := by
    funext xs
    simp only [residual, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  have h := A.remove residual identity
  rw [he] at h
  simp only [map_sub, map_add, map_smul, A.constantTest, hμ, A.halfTest,
    hb, A.smallUnsigned, A.smallSigned, smul_zero, sub_zero, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- L and R are the two band rows, C and C' the two cross rectangles,
    H the upper square. The displayed linear balance is the half-row
    subtraction in Lemma 4.3, with the old lower rows already removed. -/
theorem assemble {mob : K[X] → ℤ} (ap : SawinProgressionInput K mob)
    (hq : 1061 ≤ Fintype.card K) {L R : Weight →ₗ[ℝ] G}
    (left : RowInputs mob L) (right : RowInputs mob R)
    (E C C' H : G)
    (balance : (2:ℝ) • E = L prime + R prime + C + C' + (2:ℝ) • H)
    (transfer : SawinProgressionInput K mob → roomFor (Fintype.card K) outer →
      C = 0 ∧ C' = 0 ∧ H = 0) : E = 0 := by
  have h : 1061 ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  obtain ⟨e,f,g⟩ := transfer ap (outerRoom h)
  rw [row_zero ap h left, row_zero ap h right, e, f, g] at balance
  simp only [smul_zero, add_zero] at balance
  exact (smul_eq_zero.mp balance).resolve_left (by norm_num)

theorem classification :
    gained = [1061,1063,1069] ∧ remaining.length = 189 - 3 ∧
    (∀ q ∈ gained, Nat.Prime q ∧ roomFor q bandPairs ∧ roomFor q outer) := by
  refine ⟨field_count.2.2.1, field_count.2.2.2.1, ?_⟩
  intro q hq
  have h : 1061 ≤ (q:ℝ) := by exact_mod_cast least_order hq
  refine ⟨?_,pairRoom h,outerRoom h⟩
  rcases (gained_class q).mp hq with rfl | rfl | rfl <;> decide +kernel

end
end ExactOddAsymptotic.Threshold.OverHalf
