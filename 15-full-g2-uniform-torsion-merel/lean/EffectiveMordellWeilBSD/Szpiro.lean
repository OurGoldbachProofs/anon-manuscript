module

public import EffectiveMordellWeilBSD.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

theorem ramificationDefect : (1:ℝ) - 1/3 - 1/2 = 1/6 := by norm_num

/-- Additive primes away from six. After clearing denominators the
remaining valuations above zero and 1728 pay for the local defect. -/
theorem additiveCharge (a b d : ℕ) (ha : d ≤ 3*a) (hb : d ≤ 2*b)
    (h : d ≤ 10) :
    6 + d ≤ 12 + 2*(3*a-d) + 3*(2*b-d) := by
  interval_cases d <;> omega

theorem tameCharge (a b d contact f : ℕ) (ha : d ≤ 3*a) (hb : d ≤ 2*b)
    (h : d ≤ 10) (one : contact ≤ 1)
    (reduction : (f = 0 ∧ d = 0 ∧ (contact = 0 ∨ a > 0 ∨ b > 0)) ∨
      (f = 1 ∧ d = 0) ∨ 2 ≤ f) :
    6*contact+d ≤ 6*f + 2*(3*a-d)+3*(2*b-d) := by
  have := additiveCharge a b d ha hb h
  omega

/-- The additive correction is included before absorbing epsilon. -/
theorem modifiedSzpiro {h d t D N ε C F : ℝ}
    (abc : EffectiveABC h D t ε C)
    (ram : t+d/6 ≤ h/3 + h/2 + N + F)
    (hd : 0 ≤ d) (he : 0 ≤ ε) (hs : ε < 1/6) :
    h+d ≤ (D+N+C+F)/(1/6-ε) := by
  unfold EffectiveABC at abc
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  linarith only [abc,ram,mul_nonneg hd he]

theorem chooseEpsilon {η : ℝ} (h : 0 < η) :
    1 / ((1:ℝ)/6 - η/(6*(6+η))) = 6+η := by
  have : 0 < 6+η := by linarith
  field_simp
  ring

theorem periodLogBound {h d N η C F u : ℝ}
    (sz : h+d ≤ (6+η)*N+C) (period : 12*u ≤ h+d+F) :
    u ≤ (1/2+η/12)*N + (C+F)/12 := by
  linarith

theorem heightSaving {h d N δ C u : ℝ}
    (sz : h+d ≤ (6-δ)*N) (period : 12*u ≤ h+d+C) :
    u ≤ (1/2-δ/12)*N+C/12 := by
  linarith

theorem goldfeldLog {h d N ε C F loss sha u : ℝ}
    (sz : h+d ≤ (6+6*ε)*N+C) (period : 12*u ≤ h+d+F)
    (analytic : loss ≤ ε*N/2) (bsd : sha ≤ u+loss) :
    sha ≤ (1/2+ε)*N+(C+F)/12 := by
  linarith

theorem discriminantCorollary {N Δ ε C S : ℝ}
    (e : 0 ≤ ε) (cond : N ≤ Δ) (b : S ≤ (1/2+ε)*N+C) :
    S ≤ (1/2+ε)*Δ+C := by
  apply b.trans
  gcongr

theorem exponentiate {N ε S C : ℝ} (hn : 0 < N) (hs : 0 < S)
    (h : Real.log S ≤ (1/2+ε)*Real.log N+C) :
    S ≤ Real.exp C * N^((1:ℝ)/2+ε) := by
  rw [Real.rpow_def_of_pos hn, ← Real.exp_add, ← Real.log_le_log_iff hs (Real.exp_pos _),
    Real.log_exp]
  linarith

theorem excludeFalseSaving {N : ℝ} (hn : 0 < N) :
    ∃ h d : ℝ, 0 ≤ h ∧ 0 ≤ d ∧ h ≤ 3*N ∧ h+d=6*N := by
  exact ⟨3*N,3*N,by positivity,by positivity,le_rfl,by ring⟩

#print axioms ramificationDefect
#print axioms additiveCharge
#print axioms tameCharge
#print axioms modifiedSzpiro
#print axioms chooseEpsilon
#print axioms periodLogBound
#print axioms heightSaving
#print axioms goldfeldLog
#print axioms discriminantCorollary
#print axioms exponentiate
#print axioms excludeFalseSaving

end EffectiveMordellWeilBSD
