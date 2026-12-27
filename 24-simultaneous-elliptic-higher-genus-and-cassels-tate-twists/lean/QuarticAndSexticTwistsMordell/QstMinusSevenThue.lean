module

public import QuarticAndSexticTwistsMordell.QstMinusSevenNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell



/-- The coefficient of β in β(a+bβ)³. -/
def m7Thue (a b : ℤ) := a ^ 3 + 3 * a ^ 2 * b - 3 * a * b ^ 2 - 3 * b ^ 3

def m7Re (a b : ℤ) := -2 * (3 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3)

lemma m7CubicIdentity (a b : ℤ) :
    m7Norm (m7Re a b) (m7Thue a b) = 2 * m7Norm a b ^ 3 := by
  unfold m7Norm m7Re m7Thue
  ring

lemma m7EvenDescent {f z : ℤ} (hf : 0 < f) (hz : (4 * z + 1) ^ 2 + 7 = (2 * f) ^ 3) :
    ∃ a b : ℤ, m7Thue a b = 1 ∧ m7Norm a b = f := by
  let r := 2 * z
  have hr : r ^ 2 + r + 2 = 2 * f ^ 3 := by unfold r; linarith
  obtain ⟨a, b, hn, t, ht⟩ := m7Factor f hf r ⟨2 * f ^ 2, by rw [hr]; ring⟩
  have hpow : r * (a - b * r) ^ 3 = (r ^ 2 + r + 2) * z * t ^ 3 := by
    rw [ht, mul_pow, hr]
    unfold r
    ring
  have hv : m7Thue a b ^ 2 = 1 := by
    apply m7Unit (t := 1) (d := 2) (y := r) (u := m7Re a b) (by decide)
    · rw [one_mul, one_mul]
      exact (m7CubicIdentity a b).trans (by rw [hn, hr])
    · refine ⟨-z * t ^ 3 - 3 * a ^ 2 * b + 3 * (r - 1) * a * b ^ 2 +
          (1 + r - r ^ 2) * b ^ 3, ?_⟩
      unfold m7Re m7Thue
      linear_combination -hpow
  rcases sq_eq_one_iff.mp hv with h | h
  · exact ⟨a, b, h, hn⟩
  · refine ⟨-a, -b, ?_, ?_⟩
    · unfold m7Thue at h ⊢
      linear_combination -h
    · simp [m7Norm, ← hn]

theorem m7Descent {x y : ℤ} (h : y ^ 2 = x ^ 3 + (-7)) :
    ∃ a b : ℤ, m7Thue a b = 1 ∧ x = 2 * m7Norm a b := by
  have hxy : y ^ 2 + 7 = x ^ 3 := by linarith
  have hx : 0 < x := by
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg x)]
  have he : Even x := Int.not_odd_iff_even.mp (m7OddImpossible hxy hx)
  obtain ⟨f, rfl⟩ := even_iff_two_dvd.mp he
  have hy : Odd y := by
    apply Int.not_even_iff_odd.mp
    intro h0
    have h1 : Even (y ^ 2) := (Int.even_pow' (by decide : 2 ≠ 0)).mpr h0
    have h2 : Even ((2 * f) ^ 3) := (Int.even_pow' (by decide : 3 ≠ 0)).mpr he
    rw [Int.even_iff] at h1 h2
    omega
  obtain ⟨z, hz⟩ : ∃ z : ℤ, y = 4 * z + 1 ∨ -y = 4 * z + 1 := by
    rw [Int.odd_iff] at hy
    by_cases hz : y % 4 = 1
    · exact ⟨y / 4, Or.inl (by omega)⟩
    · exact ⟨-y / 4, Or.inr (by omega)⟩
  have heq : (4 * z + 1) ^ 2 + 7 = (2 * f) ^ 3 := by
    rcases hz with hz | hz <;> rw [← hz] <;> simpa using hxy
  obtain ⟨a, b, ha, hb⟩ := m7EvenDescent (by omega) heq
  exact ⟨a, b, ha, by rw [hb]⟩

theorem m7Ascent {a b : ℤ} (h : m7Thue a b = 1) :
    (2 * m7Re a b + 1) ^ 2 = (2 * m7Norm a b) ^ 3 + (-7) := by
  have he := m7CubicIdentity a b
  rw [h] at he
  unfold m7Norm at he ⊢
  linear_combination 4 * he

lemma m7Small {a b : ℤ} (h : m7Thue a b = 1) (hn : m7Norm a b ≤ 16) :
    (a = 1 ∧ b = 0) ∨ (a = -2 ∧ b = 3) := by
  unfold m7Norm at hn
  have ha : a ^ 2 ≤ 18 := by nlinarith [sq_nonneg (a + 4 * b)]
  have hb : b ^ 2 ≤ 9 := by nlinarith [sq_nonneg (2 * a + b)]
  have ha1 : -4 ≤ a := by by_contra! he; nlinarith
  have ha2 : a ≤ 4 := by by_contra! he; nlinarith
  have hb1 : -3 ≤ b := by by_contra! he; nlinarith
  have hb2 : b ≤ 3 := by by_contra! he; nlinarith
  have hfin : ∀ i : Fin 9, ∀ j : Fin 7, m7Thue (i.val - 4 : ℤ) (j.val - 3 : ℤ) = 1 →
      ((i.val - 4 : ℤ) = 1 ∧ (j.val - 3 : ℤ) = 0) ∨
      ((i.val - 4 : ℤ) = -2 ∧ (j.val - 3 : ℤ) = 3) := by decide
  let i : Fin 9 := ⟨(a + 4).toNat, by omega⟩
  let j : Fin 7 := ⟨(b + 3).toNat, by omega⟩
  have he := hfin i j
  rw [show (i.val - 4 : ℤ) = a by simp [i]; omega,
      show (j.val - 3 : ℤ) = b by simp [j]; omega] at he
  exact he h

/-- Exact equivalence, leaving only the indicated cubic equation to solve. -/
theorem m7CompleteEquiv :
    (∀ x y : ℤ, y ^ 2 = x ^ 3 + (-7) ↔
        (x = 2 ∧ (y = 1 ∨ y = -1)) ∨ (x = 32 ∧ (y = 181 ∨ y = -181))) ↔
    (∀ a b : ℤ, m7Thue a b = 1 → (a = 1 ∧ b = 0) ∨ (a = -2 ∧ b = 3)) := by
  constructor
  · intro hs a b h
    apply m7Small h
    have he := (hs _ _).mp (m7Ascent h)
    omega
  · intro ht x y
    constructor
    · intro h
      obtain ⟨a, b, ha, hx⟩ := m7Descent h
      rcases ht a b ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        norm_num [m7Norm] at hx
        exact ⟨hx, sq_eq_one_iff.mp (by rw [h, hx]; decide)⟩
      · right
        norm_num [m7Norm] at hx
        exact ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h, hx]; decide)⟩
    · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> decide

end QuarticAndSexticTwistsMordell
