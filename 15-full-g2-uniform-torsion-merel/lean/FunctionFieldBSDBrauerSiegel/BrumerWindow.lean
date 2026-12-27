module

public import FunctionFieldBSDBrauerSiegel.WeilFejer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

variable {d : ℕ}

theorem windowPower (hd : 1 < d) {x : ℝ} (hx : 1 < x) :
    x ^ window d x ≤ (d : ℝ) := by
  have hD : (1 : ℝ) < d := by exact_mod_cast hd
  have h1 := Real.log_pos hD
  have h2 := Real.log_pos hx
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow]
  exact (le_div_iff₀ h2).mp (Nat.floor_le (div_nonneg h1.le h2.le))

theorem smoothRounding {L M r D K : ℝ} (hL : 0 < L) (hM : 1 ≤ M)
    (hgap : L < M + 1) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (h : r * M^2 ≤ D*M + K*D) :
    r ≤ D / L + (2 + 4*K)*D / L^2 := by
  have hm : 0 < M := by linarith
  have h2 : L ≤ 2*M := by linarith
  have h3 : L^2 ≤ 4*M^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 hL.le, mul_le_mul_of_nonneg_right h2 hm.le]
  have ha : D / M ≤ D / L + 2*D / L^2 := by
    field_simp
    have hh : L^2 ≤ L*M + 2*M := by
      nlinarith only [mul_le_mul_of_nonneg_left hgap.le hL.le, h2]
    nlinarith only [mul_le_mul_of_nonneg_left hh hD]
  have hb : K*D / M^2 ≤ 4*K*D / L^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg hK hD)]
  calc
    _ ≤ (D*M + K*D) / M^2 := (le_div_iff₀ (by positivity)).mpr h
    _ = D / M + K*D / M^2 := by field_simp
    _ ≤ _ := (add_le_add ha hb).trans_eq (by ring)

theorem brumerUlmer (S : Spectrum d) (hd : 1 < d) {C x : ℝ}
    (hx : 1 < x) (hc : 0 ≤ C) (B : TraceBudget S C x) :
    (central S : ℝ) ≤ rankCap d C x := by
  have hD : (1 : ℝ) < d := by exact_mod_cast hd
  have hL := div_pos (Real.log_pos hD) (Real.log_pos hx)
  have hK : 0 ≤ slopeCost C x := by unfold slopeCost; positivity
  unfold rankCap
  dsimp only
  by_cases h : 1 ≤ Real.log d / Real.log x
  · have hm : 1 ≤ (window d x : ℝ) := by
      exact_mod_cast Nat.le_floor (n := 1) (by simpa using h)
    apply smoothRounding hL hm (Nat.lt_floor_add_one _) (by positivity) hK
    exact (traceCeiling S hx hc B _).trans (by gcongr; exact windowPower hd hx)
  · have ht : (central S : ℝ) ≤ d := by exact_mod_cast centralBound S
    exact (ht.trans (le_div_self (by positivity) hL (le_of_not_ge h))).trans
      (le_add_of_nonneg_right (by positivity))

theorem halfSlope {C q x : ℝ} (hq : q = x^2) :
    rankCap d C x = d / (2*(Real.log d / Real.log q)) +
      ((2+4*slopeCost C x)/4) * d / (Real.log d / Real.log q)^2 := by
  rw [hq, Real.log_pow]
  push_cast
  unfold rankCap
  dsimp only
  ring

/-- The local and invariant terms have opposite signs in the explicit formula. -/
theorem curveBudget (S : Spectrum d) {g b t x : ℝ}
    (hg : 0 ≤ g) (hb : 0 ≤ b) (ht : 0 ≤ t) (hx : 1 < x)
    (localSum invariant : ℕ → ℝ)
    (formula : ∀ k, 0 < k → moment S k = invariant k - localSum k)
    (euler : ∀ k, 0 < k → |localSum k| ≤ 2*g*(x^k + 2*b + (x^k)⁻¹))
    (fixed : ∀ k, 0 < k → |invariant k| ≤ 2*t*(x^k + (x^k)⁻¹)) :
    TraceBudget S (4*(g*(1+b)+t)) x := by
  intro k hk
  rw [formula k hk]
  have h : 1 ≤ x ^ k := one_le_pow₀ hx.le
  have hi := inv_le_one_of_one_le₀ h
  refine (abs_sub _ _).trans ((add_le_add (fixed k hk) (euler k hk)).trans ?_)
  have ha : x^k + (x^k)⁻¹ ≤ 2*x^k := by linarith
  have hb' : x^k + 2*b + (x^k)⁻¹ ≤ 2*(1+b)*x^k := by
    nlinarith only [ha, mul_le_mul_of_nonneg_left h hb]
  nlinarith only [mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_left hb' hg]

theorem algebraicRank (S : Spectrum d) (A : BSDData S) (hd : 1 < d) {C x : ℝ}
    (hx : 1 < x) (hc : 0 ≤ C) (B : TraceBudget S C x) :
    (A.rank : ℝ) ≤ rankCap d C x := by
  rw [A.order]
  exact brumerUlmer S hd hx hc B

#print axioms windowPower
#print axioms smoothRounding
#print axioms brumerUlmer
#print axioms halfSlope
#print axioms curveBudget
#print axioms algebraicRank

end FunctionFieldBSDBrauerSiegel
