import Mathlib

/-! # Realizing finitely many ordered group signs by integers

Eliminate one coordinate at a time. A pivot of minimal absolute
value divided by its coefficient's absolute value allows a move to its
zero hyperplane without crossing any other hyperplane. After induction
a small integer displacement restores all strict signs. -/

namespace AlgebraicLifting.Intersection

variable {Γ ι : Type} [AddCommGroup Γ] [LinearOrder Γ]

def RealizesSign (x : Γ) (n : ℤ) : Prop :=
  (x = 0 ↔ n = 0) ∧ (0 < x ↔ 0 < n)

theorem exists_sign (x : Γ) : ∃ n : ℤ, RealizesSign x n := by
  rcases lt_trichotomy 0 x with h|h|h
  · exact ⟨1, by simp [RealizesSign,h,h.ne']⟩
  · subst x; exact ⟨0,by simp [RealizesSign]⟩
  exact ⟨-1, by simp [RealizesSign,h.ne,h.not_gt]⟩

theorem RealizesSign.neg_iff {x : Γ} {n : ℤ} (h : RealizesSign x n) :
    x < 0 ↔ n < 0 := by
  rw [← not_le,← not_le,le_iff_lt_or_eq,le_iff_lt_or_eq, h.2, show 0 = x ↔ x = 0 from eq_comm,
    h.1, show 0 = n ↔ n = 0 from eq_comm]

variable [IsOrderedAddMonoid Γ]

theorem RealizesSign.descale {x : Γ} {n a : ℤ} (h : RealizesSign (a • x) n)
    (ha : 0 < a) : RealizesSign x n := by
  have hp : 0 < a • x ↔ 0 < x := by
    simpa only [smul_zero] using (zsmul_lt_zsmul_iff_right (a := 0) (b := x) ha)
  simpa only [RealizesSign,smul_eq_zero,ha.ne',false_or,hp] using h

theorem RealizesSign.smul {x : Γ} {n : ℤ} (h : RealizesSign x n) (a : ℤ) :
    RealizesSign (a • x) (a * n) := by
  refine ⟨by rw [smul_eq_zero, h.1, mul_eq_zero], ?_⟩
  rcases lt_trichotomy 0 a with ha|ha|ha
  · rw [← smul_zero a (A := Γ),zsmul_lt_zsmul_iff_right ha,h.2,mul_pos_iff_of_pos_left ha]
  · subst a; simp
  have hp : 0 < -a := neg_pos.mpr ha
  have h1 : (-a) • x < 0 ↔ x < 0 := by
    simpa only [smul_zero] using (zsmul_lt_zsmul_iff_right (a := x) (b := 0) hp)
  rw [neg_smul,neg_neg_iff_pos] at h1
  rw [h1, h.neg_iff]
  simp [mul_pos_iff, ha, ha.not_gt]

theorem RealizesSign.recover {x y : Γ} {b c N : ℤ} (hr : RealizesSign (x-y) b)
    (hy : RealizesSign y c) (hle : |y| ≤ |x|) (hN : |c| < N) :
    RealizesSign x (N * b + c) := by
  rcases lt_trichotomy y x with h|h|h
  · have hx : 0 < x := by
      by_contra! hn
      rw [abs_of_nonpos hn, abs_of_nonpos (h.le.trans hn), neg_le_neg_iff] at hle
      exact h.not_ge hle
    have hb : 0 < b := hr.2.mp (sub_pos.mpr h)
    have hc := abs_lt.mp hN
    have ht : 0 < N * b + c := by
      have hm := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega)
        ((abs_nonneg c).trans hN.le)
      omega
    simp [RealizesSign,hx,hx.ne',ht,ht.ne']
  · subst x
    rw [hr.1.mp (sub_self _),mul_zero,zero_add]
    exact hy
  have hx : x < 0 := by
    by_contra! hn
    rw [abs_of_nonneg hn, abs_of_nonneg (hn.trans h.le)] at hle
    exact h.not_ge hle
  have hb : b < 0 := hr.neg_iff.mp (sub_neg.mpr h)
  have ht : N * b + c < 0 := by
    have hm := mul_le_mul_of_nonneg_left (show b ≤ -1 by omega)
      ((abs_nonneg c).trans hN.le)
    have hc := abs_lt.mp hN
    omega
  simp [RealizesSign,hx.ne,hx.not_gt,ht.ne,ht.not_gt]

theorem pivot_minimum {s : Finset ι} (h : s.Nonempty)
    (d : ι → ℤ) (p : ι → Γ) (hd : ∀ i ∈ s, 0 < d i) :
    ∃ i ∈ s, ∀ j ∈ s, d j • p i ≤ d i • p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j,hj,hmin⟩ := ih hs fun q hq => hd q (Finset.mem_insert_of_mem hq)
      rcases le_total (d j • p i) (d i • p j) with hij|hji
      · refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact le_rfl
        apply (zsmul_le_zsmul_iff_right (hd j (Finset.mem_insert_of_mem hj))).mp
        rw [smul_comm (d j) (d k), smul_comm (d j) (d i)]
        refine (zsmul_le_zsmul_right (hd k (Finset.mem_insert_of_mem hk)).le hij).trans ?_
        rw [smul_comm (d k) (d i)]
        exact zsmul_le_zsmul_right (hd i (Finset.mem_insert_self _ _)).le (hmin k hk)
      refine ⟨j,Finset.mem_insert_of_mem hj,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hji
      exact hmin _ hk
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

end AlgebraicLifting.Intersection
