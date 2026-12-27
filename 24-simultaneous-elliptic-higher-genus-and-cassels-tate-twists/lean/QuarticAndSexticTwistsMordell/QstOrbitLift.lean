module
public import QuarticAndSexticTwistsMordell.QstOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell
lemma trioEnd (m : ℤ) (v : Trio) : (m • v).2.2 = m*v.2.2 := by
  rw [Prod.smul_snd, Prod.smul_snd, zsmul_eq_mul, Int.cast_id]


lemma orbitExpansion {f : Trio → Trio} (hl : tLinear f) {x v w : Trio} {m d : ℤ}
    (hx : f x = x + m • v) (hv : f v = v + d • w) (hn : tNear f d) (n : ℕ) :
    ∃ z : Trio, f^[n] x = x + m • ((n : ℤ) • v + d • ((n.choose 2 : ℤ) • w + d • z)) := by
  obtain ⟨t,ht⟩ := hn w
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(n.choose 2 : ℤ) • t + f z, ?_⟩
    rw [Function.iterate_succ_apply', hz, hl, hx, hl, hl]
    have he (a b : Trio) : f (a + b) = f a + f b := by simpa using hl a b 1
    have hs (a : Trio) (i : ℤ) : f (i • a) = i • f a := by
      have hf : f 0 = 0 := by simpa using (he 0 0).symm
      simpa [hf] using hl 0 a i
    rw [hs, hs, ht, hv, Nat.choose_succ_succ n 1]
    simp only [Nat.choose_one_right]
    push_cast
    module

lemma orbitBoost {p : ℕ} {k m : ℤ} {x v : Trio} {f : Trio → Trio} (hl : tLinear f)
    (hn : tNear f (p*k)) (hc : (p : ℤ) ∣ (p.choose 2 : ℤ) * k) (hx : f x = x + m • v) :
    ∃ u : Trio, f^[p] x = x + (m*p) • (v + (p : ℤ) • u) := by
  obtain ⟨w,hw⟩ := hn v
  obtain ⟨z,hz⟩ := orbitExpansion hl hx hw hn p
  obtain ⟨a,ha⟩ := hc
  refine ⟨a • w + (k*k) • z, ?_⟩
  rw [hz]
  congr 1
  rw [smul_add ((p : ℤ)*k), ← mul_smul, show (p:ℤ)*k*(p.choose 2:ℤ) = p*p*a by
    linear_combination (p:ℤ) * ha]
  module

/-- A simple zero modulo a prime occurs at most once on an integer orbit. -/
lemma orbitSimple {p : ℕ} {k : ℤ} (hp : p.Prime) (hc : (p : ℤ) ∣ (p.choose 2 : ℤ) * k)
    {x : Trio} (hx : x.2.2 = 0) (n : ℕ) {f : Trio → Trio} (hl : tLinear f)
    (hn : tNear f (p*k)) {m : ℤ} (hm : m ≠ 0) {v : Trio} (hv : f x = x + m • v)
    (hu : ¬(p : ℤ) ∣ v.2.2) (hz : (f^[n] x).2.2 = 0) : n = 0 := by
  induction n using Nat.strong_induction_on generalizing f m v with
  | ind n ih =>
    by_cases h0 : n = 0
    · exact h0
    obtain ⟨w,hw⟩ := hn v
    obtain ⟨z,he⟩ := orbitExpansion hl hv hw hn n
    have hz0 := hz
    rw [he] at hz
    simp only [Prod.snd_add, trioEnd, hx, zero_add,
      mul_eq_zero, hm, false_or] at hz
    have hdiv : (p:ℤ) ∣ (n:ℤ) * v.2.2 :=
      ⟨-k * ((n.choose 2:ℤ) * w.2.2 + p*k*z.2.2), by linear_combination hz⟩
    have hpn := Int.natCast_dvd_natCast.mp
      (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv).resolve_right hu)
    obtain ⟨l,rfl⟩ := hpn
    obtain ⟨u,hb⟩ := orbitBoost hl hn hc hv
    have hlt : l < p*l := by
      have hpos : 0 < l := Nat.pos_of_ne_zero fun h => h0 (by rw [h,mul_zero])
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
    have hne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hd : ¬ (p:ℤ) ∣ (v + (p:ℤ) • u).2.2 := by
      simp only [Prod.snd_add, trioEnd]
      exact fun h => hu ((dvd_add_left (dvd_mul_right _ _)).mp h)
    rw [Function.iterate_mul] at hz0
    have hzero := ih l hlt (hl.iter p) (hn.iter p) (mul_ne_zero hm hne) hb hd hz0
    rw [hzero, mul_zero]

end QuarticAndSexticTwistsMordell
