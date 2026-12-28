import MalleConjectureAndStackyTamagawaSystems.MstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {a c : ℝ} {b : ℕ} {u : ℕ → ℝ} {R : ℂ → ℂ}

theorem transferResidue (T : TauberianEulerTransfer)
    (h0 : u 0 = 0) (hu : ∀ n, 0 ≤ u n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : regularizedSeries u a b R) (he : R a = (c : ℂ)) :
    MalleAsymptotic (summatoryCount u) a b (c / (a * (Nat.factorial (b-1) : ℝ))) :=
  ⟨ha,hb,div_pos hc (mul_pos ha (by positivity)), T _ _ _ _ _ h0 hu ha hb hc hs he⟩

theorem transferTamagawa (T : TauberianEulerTransfer)
    (h0 : u 0 = 0) (hu : ∀ n, 0 ≤ u n) (ha : 0 < a) (hb : 0 < b)
    (τ : ℝ) (hτ : 0 < τ) (hs : regularizedSeries u a b R)
    (he : R a = ((a^b * τ : ℝ) : ℂ)) :
    MalleAsymptotic (summatoryCount u) a b (a^(b-1)*τ / (Nat.factorial (b-1) : ℝ)) := by
  have h := transferResidue T h0 hu ha hb (mul_pos (pow_pos ha b) hτ) hs he
  have e : a^b = a^(b-1)*a := by rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [e, mul_right_comm, mul_comm a (Nat.factorial (b-1) : ℝ), mul_div_mul_right _ _ ha.ne'] at h
  exact h

end MalleConjectureAndStackyTamagawaSystems
