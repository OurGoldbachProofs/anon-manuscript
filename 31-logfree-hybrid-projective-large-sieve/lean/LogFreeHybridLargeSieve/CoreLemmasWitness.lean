import LogFreeHybridLargeSieve.CoreLemmasTest
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem modulus (q n : ℕ) (hp : q.Prime) (hn : 2 ≤ n) (hc : Nat.Coprime q n) :
    ∃ K : ℕ, U q (2*n) = q*K ∧ Nat.Coprime q K ∧ U q (2*n-1) < K ∧
      q^2*K ≤ (q^2+1)*U q (2*n-1) := by
  have hv := (residue q n).1
  have hd : q ∣ U q (2*n) := by
    have e := congrArg (ZMod.castHom (show q ∣ q^2 from dvd_pow_self q (by decide)) (ZMod q)) hv
    simpa [ZMod.natCast_eq_zero_iff] using e
  obtain ⟨K,hK⟩ := hd
  have hk : Nat.Coprime q K := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hx : q^2 ∣ U q (2*n) := by rw [hK, sq]; exact Nat.mul_dvd_mul_left q h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hx
    rw [hv, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq, mul_comm n] at hz
    exact hp.not_dvd_one (by
      have h1 := Nat.dvd_of_mul_dvd_mul_left hp.pos hz
      rw [← hc, Nat.gcd_eq_left h1])
  refine ⟨K,hK,hk,?_⟩
  obtain ⟨i, hi⟩ : ∃ i, 2*n = i+3 := ⟨2*n-3, by omega⟩
  rw [hi, U.eq_3 q (i+1)] at hK
  rw [hi, show i+3-1 = i+2 by omega]
  have e := (growth q i hp.pos).1
  constructor
  · exact lt_of_mul_lt_mul_left (show q*U q (i+2) < q*K by rw [← hK]; exact Nat.lt_add_of_pos_right e) (Nat.zero_le q)
  rw [sq, mul_assoc q q, ← hK]
  have hu : q*U q (i+1) ≤ U q (i+2) := by rw [U.eq_3]; omega
  nlinarith

def logs (q n : ℕ) (i : Fin n) :=
  Real.log (U q (2*(n-1-i.val)+1)) - Real.log (U q (2*i.val+1))

theorem witness (q : ℕ) (hp : q.Prime) (hq : 5 ≤ q) :
    ∃ j K : ℕ, let n := 2^j
               let N := U q (2*n-1)
               U q (2*n) = q*K ∧ Nat.Coprime q K ∧ N < K ∧
               q^2*K ≤ (q^2+1)*N ∧
               9*((q:ℝ)-2)/(256*q.size) < testRatio q n ((N:ℝ)/K) (logs q n) := by
  obtain ⟨j, hj, hd⟩ := powerChoice q hq
  rw [pow_succ' 2, ← mul_assoc] at hd
  rw [pow_succ' 2] at hj
  let n := 2^j
  have he : q^2 < 2*(2*n)*q.size := by rw [← mul_assoc]; exact hd
  have hn : 2 ≤ n := by
    by_contra! h
    have ht : n = 1 := by have : 0 < n := by unfold n; positivity
                          omega
    rw [ht] at he
    have hs : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
    nlinarith
  have hc : Nat.Coprime q n := (Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))).pow_right j
  obtain ⟨K,hK,hcK,hNK,hL⟩ := modulus q n hp hn hc
  refine ⟨j,K,hK,hcK,hNK,hL,?_⟩
  have hN : 0 < U q (2*n-1) := by
    rw [show 2*n-1 = 2*n-2+1 by omega]
    exact (growth q _ hp.pos).1
  have hk : 0 < K := by omega
  apply testLower q n _ _ hq (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hNK.le)) he
  intro i
  have a := logSize q (2*n) (2*(n-1-i.val)) hp.pos (by omega)
  have b := logSize q (2*n) (2*i.val) hp.pos (by omega)
  have h : (↑(2*n) : ℝ)*q.size ≤ (q:ℝ)^2 := by exact_mod_cast hj
  have e := mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold logs
  exact abs_le.mpr ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩
end LogFreeHybridLargeSieve
