import ErdosHajnalBlockadesAndSixVertexSystems.EhbBRodl

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Maximum degree measured against a real density parameter. -/
def SparseAt (G : SimpleGraph V) (A : Finset V) (x : ℝ) : Prop :=
  ∀ v ∈ A, ((rowIn G v A).card : ℝ) ≤ x * A.card

theorem sparseAt_mono {G : SimpleGraph V} {A : Finset V} {x y : ℝ}
    (h : SparseAt G A x) (e : x ≤ y) : SparseAt G A y :=
  fun v hv => (h v hv).trans (mul_le_mul_of_nonneg_right e (by positivity))

theorem sparsity_crossing {x c a : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hc' : c < 1) (ha : 2 ≤ a) : ∃ n : ℕ, c ^ (a^n) < x := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hx hc'
  have h₁ : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h₂ : (n:ℝ) ≤ a^n := h₁.trans (pow_le_pow_left₀ (by norm_num) ha _)
  exact ⟨n,(Real.rpow_le_rpow_of_exponent_ge hc hc'.le h₂).trans_lt (by rwa [Real.rpow_natCast])⟩

theorem sparsity_budget {y a t m n q : ℝ} (hy : 0 < y) (hy' : y ≤ 1)
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hn : 0 ≤ n)
    (hm : y^(2*t) * n ≤ m) (hq : y^(a*t) * m ≤ q) :
    (y^a)^(2*t) * n ≤ q := by
  have he : a*t + 2*t ≤ a*(2*t) := by nlinarith
  rw [← Real.rpow_mul hy.le]
  apply le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hy hy' he) hn)
  rw [Real.rpow_add hy, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm (Real.rpow_pos_of_pos hy _).le).trans hq

/-- Iterative sparsification with the real exponents of Nguyen, Lemma 2.10.
A finite geometric schedule suffices. No limit of induced graphs is taken. -/
theorem iterative_sparsification {G : SimpleGraph V} {S : Finset V} {x c a t : ℝ}
    (hx : 0 < x) (hxc : x ≤ c) (hc : c < 1) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (start : ∃ A ⊆ S, SparseAt G A c ∧ c^t * S.card ≤ A.card)
    (step : ∀ y : ℝ, x ≤ y → y ≤ c → ∀ A ⊆ S, SparseAt G A y →
      y^(2*t) * S.card ≤ A.card →
      ∃ B ⊆ A, SparseAt G B (y^a) ∧ y^(a*t) * A.card ≤ B.card) :
    ∃ T ⊆ S, SparseAt G T x ∧ x^(2*a*t) * S.card ≤ T.card := by
  have hc' := hx.trans_le hxc
  have hax : x^a ≤ x := (Real.rpow_lt_self_of_lt_one hx (hxc.trans_lt hc) (by linarith)).le
  have hstep : ∀ (n : ℕ) (y : ℝ) (A : Finset V), x^a ≤ y → y ≤ c → A ⊆ S →
      SparseAt G A y → y^(2*t) * S.card ≤ A.card → y^(a^n) < x →
      ∃ T ⊆ S, SparseAt G T x ∧ x^(2*a*t) * S.card ≤ T.card := by
    intro n
    induction n with
    | _ =>
      intro y A hy hcy hA hs hw hstop
      by_cases h : y ≤ x
      · refine ⟨A,hA,sparseAt_mono hs h,?_⟩
        rw [show 2*a*t = a*(2*t) by ring, Real.rpow_mul hx.le]
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hy (by linarith)) (by positivity)).trans hw
      · first
        | rw [pow_zero,Real.rpow_one] at hstop
          exact (h hstop.le).elim
        | rename_i m ih
          have hxy := le_of_not_ge h
          have hy' := hx.trans_le hxy
          have h' := hcy.trans_lt hc
          obtain ⟨B,hb,hb',hB⟩ := step y hxy hcy A hA hs hw
          rw [pow_succ',Real.rpow_mul hy'.le] at hstop
          exact ih _ B (Real.rpow_le_rpow hx.le hxy (by linarith))
            ((Real.rpow_lt_self_of_lt_one hy' h' (by linarith)).le.trans hcy) (hb.trans hA)
            hb' (sparsity_budget hy' h'.le ha ht (by positivity) hw hB) hstop
  obtain ⟨n,hn⟩ := sparsity_crossing hx hc' hc ha
  obtain ⟨A,hA,hsp,hsize⟩ := start
  exact hstep n c A (hax.trans hxc) le_rfl hA hsp
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hc' hc.le (by linarith : t ≤ 2*t))
      (by positivity)).trans hsize) hn

end Ehb
