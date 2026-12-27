module
public import CubicTwistsAndSumOfTwoCubes.CtcTorsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma free_mul {a b : ℕ} (ha : CubeFree a) (hb : CubeFree b) (hc : a.Coprime b) :
    CubeFree (a*b) := by
  refine ⟨mul_pos ha.1 hb.1, fun p hp => ?_⟩
  rw [Nat.factorization_mul ha.1.ne' hb.1.ne', Finsupp.add_apply]
  by_cases h : p ∣ a
  · have e : ¬p ∣ b := fun h' => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h h')
    rw [Nat.factorization_eq_zero_of_not_dvd e, add_zero]
    exact ha.2 p hp
  · rw [Nat.factorization_eq_zero_of_not_dvd h, zero_add]
    exact hb.2 p hp

lemma factor_cube {n p : ℕ} (hp : Nat.Prime p) (hn : 0 < n)
    (h : 3 ≤ n.factorization p) : p^3 ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 3 hp.ne_zero) hn.ne']
  intro q
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases e : q = p
  · simpa [e,hp.factorization_self] using h
  · simp [hp.factorization, Ne.symm e]

lemma cube_clean (N : ℕ) (hn : 0 < N) (hs : ∀ p : ℕ, Nat.Prime p → p ∣ N → p^3 ≡ 1 [MOD 9]) :
    ∃ d k : ℕ, 0 < d ∧ CubeFree k ∧ N = d^3*k ∧ k ≡ N [MOD 9] := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : ∀ p : ℕ, Nat.Prime p → N.factorization p < 3
    · exact ⟨1,N,by decide,⟨hn,h⟩,by simp,Nat.ModEq.refl _⟩
    push Not at h
    obtain ⟨p,hp,hp3⟩ := h
    obtain ⟨m,hm⟩ := factor_cube hp hn hp3
    have hm0 : 0 < m := by by_contra! e; simp [hm, Nat.eq_zero_of_le_zero e] at hn
    have ml : m < N := by
      rw [hm]
      exact lt_mul_of_one_lt_left hm0 (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨d,k,hd,hk,hc,hmod⟩ := ih m ml hm0 (fun q hq hqm =>
      hs q hq (hm.symm ▸ dvd_mul_of_dvd_right hqm (p^3)))
    have he := hs p hp (hm.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 3 ≠ 0)) m)
    refine ⟨p*d,k,mul_pos hp.pos hd,hk,by rw [hm,hc]; ring, hmod.trans ?_⟩
    rw [hm]
    simpa using (he.symm.mul (Nat.ModEq.refl m))

def cyclo (m : ℕ) : ℕ := 1 + 9*m*(3*m-1)

lemma cyclo_split {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (hd : p ∣ cyclo m) :
    p^3 ≡ 1 [MOD 9] := by
  let : Fact p.Prime := ⟨hp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold cyclo at eq
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)] at eq
  push_cast at eq
  let z := 1 - 9*(m : ZMod p)
  have e3 : z^3 = 1 := by
    unfold z
    linear_combination -27*(m : ZMod p)*eq
  have e1 : z ≠ 1 := by
    unfold z
    intro h
    have : 9*(m : ZMod p) = 0 := by linear_combination -h
    simp [this] at eq
  have e0 : z ≠ 0 := by intro h; simp [h] at e3
  have e := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one e0)
  rw [orderOf_eq_prime e3 e1] at e
  obtain ⟨k,hk⟩ := e
  have := hp.pos
  rw [show p = 3*k+1 by omega]
  change (3*k+1)^3 % 9 = 1 % 9
  rw [show (3*k+1)^3 = 1+9*(3*k^3+3*k^2+k) by ring]
  simp

lemma consecutive {m : ℕ} (hm : 0 < m) (hf : CubeFree m) :
    ∃ n : ℕ, m ≤ n ∧ CubeFree n ∧ n ≡ m [MOD 9] ∧
      ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x^3+y^3 = n := by
  obtain ⟨d,k,hd,hk,he,hmod⟩ := cube_clean (cyclo m) (by unfold cyclo; omega)
    (fun _ hp => cyclo_split hm hp)
  have co : m.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpk
    have hc : p ∣ cyclo m := he.symm ▸ dvd_mul_of_dvd_right hpk _
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hpm 9) (3*m-1))).mpr hc)
  have hmod' : k ≡ 1 [MOD 9] := hmod.trans (by
    unfold cyclo Nat.ModEq
    rw [mul_assoc]; simp)
  refine ⟨m*k, Nat.le_mul_of_pos_right m hk.1, free_mul hf hk co,
    by simpa using (Nat.ModEq.refl m).mul hmod', (9*(m:ℚ)-1)/(3*d), 1/(3*d), ?_,
    by positivity, ?_⟩
  · have h : (1:ℚ) ≤ m := by exact_mod_cast hm
    exact div_pos (by linarith) (by positivity)
  · unfold cyclo at he
    have eq := congrArg (fun k : ℕ => (k : ℚ)) he
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)] at eq
    push_cast at eq
    push_cast
    field_simp
    grind +ring

lemma seeds (a : ℕ) (ha : a < 9) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 17 ∧ b % 9 = a ∧ CubeFree b := by
  have aux : ∀ i : Fin 9, ∃ b : Fin 18, 0 < b.val ∧ b.val%9 = i.val ∧
      ∀ p : Fin 18, 2 ≤ p.val → ¬ p.val^3 ∣ b.val := by decide +kernel
  obtain ⟨b,hb,e,h⟩ := aux ⟨a,ha⟩
  refine ⟨b,hb,by omega,e,hb,fun p hp => ?_⟩
  by_contra! he
  have hd := factor_cube hp hb he
  have hl := Nat.le_of_dvd hb ((dvd_pow_self p (by decide : 3 ≠ 0)).trans hd)
  exact h ⟨p,by omega⟩ hp.two_le hd

theorem unbounded_every_residue (a L : ℕ) (ha : a < 9) :
    ∃ n : ℕ, L < n ∧ CubeFree n ∧ n % 9 = a ∧
      ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x^3+y^3 = n := by
  obtain ⟨b,hb,hb',e,hf⟩ := seeds a ha
  obtain ⟨p,hp,hl,hm⟩ := Nat.exists_prime_gt_modEq_one (L+17) (by decide : 9 ≠ 0)
  have hc : p.Coprime b := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd hb h
    omega)
  obtain ⟨n,hn,hnf,hmod,hxy⟩ := consecutive (mul_pos hp.pos hb) (free_mul (free_prime hp) hf hc)
  have he : n ≡ b [MOD 9] := hmod.trans (by simpa using hm.mul (Nat.ModEq.refl b))
  have := Nat.le_mul_of_pos_right p hb
  exact ⟨n,by omega,hnf,Eq.trans he e,hxy⟩

end CubicTwistsAndSumOfTwoCubes
