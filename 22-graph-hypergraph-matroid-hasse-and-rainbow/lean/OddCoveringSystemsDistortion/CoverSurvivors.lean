import Mathlib
import OddCoveringSystemsDistortion.CoverStage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

variable {ι : Type*}

abbrev Mark (ι : Type*) := Finset ℕ × (ι → ℚ) × ℚ

def payIncr (F : (ι → ℚ) → ℚ) (x v : ι → ℚ) : ℚ := F (x + v) - F x

def clipped (F : (ι → ℚ) → ℚ) (t : ℚ) (x : ι → ℚ) : ℚ := max t (F x)

/-- Increasing differences are needed only on the nonnegative orthant. -/
def rising (F : (ι → ℚ) → ℚ) : Prop :=
  ∀ x y v, 0 ≤ x → x ≤ y → 0 ≤ v → 0 ≤ payIncr F x v ∧ payIncr F x v ≤ payIncr F y v

theorem clipped_step {x y t : ℚ} (h : x ≤ y) :
    max t y - max t x = min (y - x) (max 0 (y - t)) := by
  rcases le_total t x with ht | ht
  · rw [max_eq_right ht, max_eq_right (ht.trans h), max_eq_right (sub_nonneg.mpr (ht.trans h)),
      min_eq_left (by linarith)]
  rw [max_eq_left ht]
  rcases le_total t y with h' | h'
  · rw [max_eq_right h', max_eq_right (sub_nonneg.mpr h'), min_eq_right (by linarith)]
  rw [max_eq_left h', max_eq_left (sub_nonpos.mpr h'), min_eq_right (sub_nonneg.mpr h),
    sub_self]

theorem rising_clip {F : (ι → ℚ) → ℚ} (hr : rising F) (t : ℚ) :
    rising (clipped F t) := by
  intro x y v hx hy hv
  obtain ⟨ha,hb⟩ := hr x y v hx hy hv
  have hc := ha.trans hb
  have he : F (x + v) ≤ F (y + v) := by
    have h := (hr (x+v) (x+v) (y-x) (add_nonneg hx hv) le_rfl (sub_nonneg.mpr hy)).1
    rw [payIncr, show x+v+(y-x) = y+v by abel] at h
    exact sub_nonneg.mp h
  unfold payIncr clipped
  rw [clipped_step (sub_nonneg.mp ha), clipped_step (sub_nonneg.mp hc)]
  exact ⟨le_min ha (le_max_left _ _), min_le_min hb
    (max_le_max le_rfl (by linarith))⟩

def addMarks : List (Mark ι) → ℕ → (ι → ℚ)
  | [], _ => 0
  | m :: ms, y => (if y ∈ m.1 then m.2.1 else 0) + addMarks ms y

def markPrice (F : (ι → ℚ) → ℚ) : List (Mark ι) → (ι → ℚ) → ℚ
  | [], _ => 0
  | m :: ms, x => m.2.2 * payIncr F x m.2.1 + markPrice F ms (x + m.2.1)

def markCaps (U : Finset ℕ) (N : ℕ) (ms : List (Mark ι)) : Prop :=
  ∀ m ∈ ms, 0 ≤ m.2.1 ∧ (((U ∩ m.1).card : ℕ) : ℚ) ≤ N * m.2.2

theorem survivors_step {F : (ι → ℚ) → ℚ} (hr : rising F)
    {U : Finset ℕ} {N : ℕ} (ms : List (Mark ι)) (hm : markCaps U N ms)
    (x : ι → ℚ) (z : ℕ → ι → ℚ) (hz : ∀ y, 0 ≤ z y ∧ z y ≤ x) :
    (∑ y ∈ U, F (z y + addMarks ms y)) ≤
      (∑ y ∈ U, F (z y)) + N * markPrice F ms x := by
  induction ms generalizing x z with
  | nil => simp [addMarks, markPrice]
  | cons m ms ih =>
    obtain ⟨hv,hcap⟩ := hm m List.mem_cons_self
    let z' := fun y => z y + if y ∈ m.1 then m.2.1 else 0
    have hz' : ∀ y, 0 ≤ z' y ∧ z' y ≤ x + m.2.1 := by
      intro y
      dsimp [z']
      split
      · exact ⟨add_nonneg (hz y).1 hv, add_le_add_left (hz y).2 _⟩
      · exact ⟨add_nonneg (hz y).1 le_rfl, add_le_add (hz y).2 hv⟩
    have h₁ := ih (fun a h => hm a (List.mem_cons_of_mem _ h)) _ z' hz'
    have hx := (hz 0).1.trans (hz 0).2
    have h₂ : (∑ y ∈ U, F (z' y)) ≤ (∑ y ∈ U, F (z y)) +
        (N * m.2.2 * payIncr F x m.2.1) := by
      calc
        _ ≤ ∑ y ∈ U, (F (z y) + if y ∈ m.1 then payIncr F x m.2.1 else 0) := by
          apply Finset.sum_le_sum
          intro y _
          dsimp [z']
          split
          · exact sub_le_iff_le_add'.mp (hr _ _ _ (hz y).1 (hz y).2 hv).2
          · simp
        _ = (∑ y ∈ U, F (z y)) + ((U ∩ m.1).card : ℚ) * payIncr F x m.2.1 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter,
            show U.filter (fun y => y ∈ m.1) = U ∩ m.1 by ext; simp]
          simp
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcap
          (hr x x _ hx le_rfl hv).1) _
    simp only [addMarks, ← add_assoc, markPrice]
    refine h₁.trans ?_
    rw [mul_add, ← mul_assoc, ← add_assoc]
    exact add_le_add_left h₂ _

theorem survivors_integral {F : (ι → ℚ) → ℚ} (hr : rising F)
    {U : Finset ℕ} {N : ℕ} (ms : List (Mark ι)) (hm : markCaps U N ms)
    (x : ι → ℚ) (hx : 0 ≤ x) (t : ℚ)
    (success : ∀ y ∈ U, 1 ≤ F (x + addMarks ms y)) :
    (U.card : ℚ) ≤ U.card * clipped F t x + N * markPrice (clipped F t) ms x := by
  have h := survivors_step (rising_clip hr t) ms hm x (fun _ => x) (fun _ => ⟨hx, le_rfl⟩)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  refine le_trans ?_ h
  calc
    _ = ∑ _ ∈ U, (1 : ℚ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun y hy => (success y hy).trans (le_max_right _ _)

theorem markPrice_nonneg {F : (ι → ℚ) → ℚ} (hr : rising F)
    {U : Finset ℕ} {N : ℕ} (hN : 0 < N) (ms : List (Mark ι)) (hm : markCaps U N ms)
    (x : ι → ℚ) (hx : 0 ≤ x) : 0 ≤ markPrice F ms x := by
  induction ms generalizing x with
  | nil => simp [markPrice]
  | cons m ms ih =>
    obtain ⟨hv,hw⟩ := hm m List.mem_cons_self
    have hn : (0 : ℚ) ≤ N * m.2.2 := le_trans (by positivity) hw
    have hp := nonneg_of_mul_nonneg_right hn (by exact_mod_cast hN)
    rw [markPrice]
    exact add_nonneg (mul_nonneg hp (hr x x _ hx le_rfl hv).1)
      (ih (fun a h => hm a (List.mem_cons_of_mem _ h)) _ (add_nonneg hx hv))

def jointPrice (t a d Y B : ℚ) : ℚ :=
  let c := 1 / (1 - d)
  let k := boost a d
  (1-t) * charge a d + max (Y + k*B) (Y + c*B - (c-k)*(1-t)/c)

theorem absorption_bound {t a d Y B U N : ℚ} (ht : t ≤ 1) (hty : t ≤ Y)
    (hd : d ≤ 1/2) (hB : 0 ≤ B) (hn : 0 < N)
    (hs : (1-a)*N ≤ U) (hu : U ≤ U*Y + N*B) : 1 ≤ jointPrice t a d Y B := by
  have hk : 0 ≤ boost a d := by
    unfold boost
    have hm := min_le_right a d
    exact div_nonneg one_pos.le (by linarith)
  have hc : 0 ≤ charge a d := div_nonneg (le_max_left _ _) (by linarith)
  refine le_trans ?_ (add_le_add_right (le_max_left (Y + boost a d * B)
    (Y + 1 / (1 - d)*B - (1 / (1 - d)-boost a d)*(1-t)/(1 / (1 - d)))) ((1-t)*charge a d))
  rcases le_total 1 Y with hy | hy
  · exact hy.trans ((le_add_of_nonneg_right (mul_nonneg hk hB)).trans
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht) hc)))
  have h : (1-a)*(1-Y) ≤ B := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hy), hu]
  have h₁ := mul_le_mul_of_nonneg_left h hk
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hty 1) hc
  have he := congrArg (fun z : ℚ => z * (1-Y)) (tilt_total (a:=a) hd)
  linarith only [h₁,h₂,he]

/-- A single joint step. Success on every surviving point is used before averaging. -/
theorem joint_survivors {F : (ι → ℚ) → ℚ} (hr : rising F)
    {U : Finset ℕ} {N : ℕ} (hN : 0 < N) (ms : List (Mark ι)) (hm : markCaps U N ms)
    (x : ι → ℚ) (hx : 0 ≤ x) {t a d : ℚ} (ht : t ≤ 1) (hd : d ≤ 1/2)
    (hs : (1-a)*N ≤ (U.card : ℚ)) (success : ∀ y ∈ U, 1 ≤ F (x + addMarks ms y)) :
    1 ≤ jointPrice t a d (clipped F t x) (markPrice (clipped F t) ms x) :=
  absorption_bound ht (le_max_left _ _) hd
    (markPrice_nonneg (rising_clip hr t) hN ms hm x hx) (by exact_mod_cast hN)
    hs (survivors_integral hr ms hm x hx t success)

theorem relaxed_threshold_gap :
    (1 - 7/10 : ℚ) * (3/5) + (1/3) * (9/10 - 3/5) = 7/25 ∧
    (7/25 : ℚ) < 1 - 7/10 := by norm_num

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.clipped_step
#print axioms OddCoveringSystemsDistortion.rising_clip
#print axioms OddCoveringSystemsDistortion.survivors_step
#print axioms OddCoveringSystemsDistortion.survivors_integral
#print axioms OddCoveringSystemsDistortion.markPrice_nonneg
#print axioms OddCoveringSystemsDistortion.absorption_bound
#print axioms OddCoveringSystemsDistortion.joint_survivors
#print axioms OddCoveringSystemsDistortion.relaxed_threshold_gap
