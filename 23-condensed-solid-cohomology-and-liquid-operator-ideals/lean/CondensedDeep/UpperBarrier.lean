import CondensedDeep.UpperSecant

/-! Two competing cuts and a common boundary in the tail credit. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}

lemma quartic_pair {x y A B p q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : p^4 ≤ x^3*A) (hb : q^4 ≤ y^3*B) :
    (p+q)^4 ≤ (x+y)^3*(A+B) := by
  rcases (show 0 ≤ p+q by positivity).eq_or_lt with hz|hz
  · rw [← hz,zero_pow (by decide : 4 ≠ 0)]
    positivity
  have hu := quartic (x := (p+q)^4*x) (y := (x+y)^4*A) (z := (p+q)^3*(x+y)*p)
    (by positivity) (by positivity) (by positivity) (by
      convert mul_le_mul_of_nonneg_left ha (show 0 ≤ (p+q)^12*(x+y)^4 by positivity) using 1 <;> ring)
  have hv := quartic (x := (p+q)^4*y) (y := (x+y)^4*B) (z := (p+q)^3*(x+y)*q)
    (by positivity) (by positivity) (by positivity) (by
      convert mul_le_mul_of_nonneg_left hb (show 0 ≤ (p+q)^12*(x+y)^4 by positivity) using 1 <;> ring)
  rcases (show 0 ≤ x+y by positivity).eq_or_lt with hz'|hz'
  · have hx' : x = 0 := by linarith only [hx,hy,hz']
    have hy' : y = 0 := by linarith only [hx,hy,hz']
    rw [hx',zero_pow (by decide : 3 ≠ 0),zero_mul] at ha
    rw [hy',zero_pow (by decide : 3 ≠ 0),zero_mul] at hb
    have hp' := le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (show (0:ℝ) ≤ 0 from le_rfl)
      (show p^4 ≤ 0^4 by simpa using ha)
    have hq' := le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (show (0:ℝ) ≤ 0 from le_rfl)
      (show q^4 ≤ 0^4 by simpa using hb)
    linarith only [hp',hq',hz]
  apply le_of_mul_le_mul_right _ hz'
  linarith only [hu,hv]

variable {b S : ℝ}

def splitFee (b S t : ℝ) := potential (max t S) + potential (min t S) / b
def splitBudget (b S t : ℝ) := 27/16 * ((max t S)^2-S^2 + b^3*(min t S)^2)

lemma splitFee_mono (hb : 0 < b) (hs : 0 ≤ S) (hq : 0 ≤ Q) (h : Q < P) :
    splitFee b S Q ≤ splitFee b S P :=
  add_le_add (potential_mono (le_max_of_le_left hq) (max_le_max h.le le_rfl))
    (div_le_div_of_nonneg_right (potential_mono (le_min hq hs)
      (min_le_min h.le le_rfl)) hb.le)

lemma split_secant (hb : 0 < b) (hs : 0 ≤ S) (hq : 0 ≤ Q) (h : Q < P) :
    (P-Q)^4 ≤ (splitFee b S P - splitFee b S Q)^3 *
      (splitBudget b S P - splitBudget b S Q) := by
  have h₁ : max Q S ≤ max P S := max_le_max h.le le_rfl
  have h₂ : min Q S ≤ min P S := min_le_min h.le le_rfl
  have h₃ : 0 ≤ max Q S := le_max_of_le_left hq
  have h₄ : 0 ≤ min Q S := le_min hq hs
  have ht : (min P S - min Q S)^4 ≤
      ((potential (min P S)-potential (min Q S))/b)^3 *
      (b^3*(27/16*((min P S)^2-(min Q S)^2))) := by
    rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 3 hb.ne')]
    exact secant (h₄.trans h₂) h₄
  have hu := quartic_pair (sub_nonneg.mpr (potential_mono h₃ h₁))
    (div_nonneg (sub_nonneg.mpr (potential_mono h₄ h₂)) hb.le)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_pow_left₀ h₃ h₁ _)))
    (mul_nonneg (pow_nonneg hb.le _) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (pow_le_pow_left₀ h₄ h₂ _))))
    (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) (secant (h₃.trans h₁) h₃) ht
  have he : max P S-max Q S+(min P S-min Q S) = P-Q := by
    linarith only [max_add_min P S,max_add_min Q S]
  rw [he] at hu
  unfold splitFee splitBudget
  convert hu using 2 <;> ring

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I}

theorem two_cut_dual (hu : ∀ i, 0 ≤ u i) (hl : 0 < L) (hb : 0 < b)
    (hs : 0 ≤ S) (hle : S ≤ total u s) (hh : Bad u s L 0)
    (hk : ∀ t ⊆ s, t.Nonempty →
      L * (credit u s - credit u (s \ t)) <
        b * pay u t + (1-b) * L * (credit u s - potential S)) :
    L^3 * mass u s ≤ 27/16*((total u s)^2-(1-b^3)*S^2) := by
  have hr : OverBudget u s L 0 (splitFee b S) := by
    intro t ht hne
    rw [splitFee,splitFee,max_eq_left hle,min_eq_right hle,zero_add]
    rcases le_total S (total u (s \ t)) with h|h
    · rw [max_eq_left h,min_eq_right h,add_sub_add_right_eq_sub]
      simpa only [credit,zero_add] using hh t ht hne
    rw [max_eq_right h,min_eq_left h]
    have hw := hk t ht hne
    unfold credit at hw
    apply lt_of_mul_lt_mul_left _ hb.le
    field_simp
    linarith only [hw]
  obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun i => root (u i))).bddAbove
  have hd : splitBudget b S 0 = 0 := by
    simp [splitBudget,max_eq_right hs,min_eq_left hs]
  have hw := price_dual (fun _ _ hq h => splitFee_mono hb hs hq h)
    hd 0 (by
      intro x y hy h
      rw [zero_mul,sub_zero]
      exact split_secant hb hs hy h) hu hl s (positive_of_bad hu hl hh)
    (le_refl (0:ℝ)) (fun i hi => hM ⟨i,hi,rfl⟩) hr
  rw [splitBudget,max_eq_left hle,min_eq_right hle] at hw
  linarith only [hw]

end CondensedDeep
