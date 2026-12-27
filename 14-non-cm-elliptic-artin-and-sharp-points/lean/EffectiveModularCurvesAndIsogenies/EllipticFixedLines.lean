module
public import EffectiveModularCurvesAndIsogenies.QuadraticLifts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
variable {p e : ℕ} [hp : Fact p.Prime]

theorem complete_square_count (b : ℕ) (ho : p ≠ 2) :
    (fixedCount b p : ℤ) = 1 + legendreSym p ((b:ℤ)^2-4) := by
  let D := (b:ℤ)^2-4
  have h₂ : (2 : ZMod p) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero p 2 ho
  let f : ZMod p → ZMod p := fun x => 2*x+b
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact mul_left_cancel₀ h₂ (add_right_cancel he)
    · intro a
      exact ⟨(a-b)/2,by unfold f; field_simp; ring⟩
  let e := Equiv.ofBijective f hf
  have h : fixedCount b p = Nat.card {z : ZMod p // z^2 = (D : ZMod p)} := by
    refine Nat.card_congr (Equiv.subtypeEquiv e ?_)
    intro x
    change fixedForm b x = 0 ↔ (2*x+b)^2 = ((D : ℤ) : ZMod p)
    unfold fixedForm D
    push_cast
    constructor
    · intro t
      linear_combination 4*t
    · intro t
      apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
      linear_combination t
  have c := legendreSym.card_sqrts p ho D
  rw [Set.toFinset_card] at c
  rw [h, Nat.card_eq_fintype_card, add_comm]
  exact c

theorem simple_at_prime (b : ℕ) (hd : (b:ZMod p)^2 ≠ 4) (a : ZMod p)
    (h : fixedForm b a = 0) : 2*a+b ≠ 0 := by
  intro t
  apply hd
  unfold fixedForm at h
  linear_combination (2*a+b)*t - 4*h

theorem fixed_order_two (he : 0 < e) :
    fixedCount 0 (p^e) = ellipticFactor 2 rootsTwo p e := by
  by_cases hp₂ : p = 2
  · subst p
    by_cases h : 2 ≤ e
    · rw [fixed_empty_of_dvd 0 (show 4 ∣ 2^e from pow_dvd_pow 2 h)
        (by simpa [fixedForm] using ramified_stops.1)]
      simp [ellipticFactor,h]
    · have := show e = 1 by omega
      subst e
      rw [pow_one, fixedCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
  have h₂ : (2 : ZMod p) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero p 2 hp₂
  have hd : ((0 : ℕ) : ZMod p)^2 ≠ 4 := by
    norm_num
    exact (show (4 : ZMod p) ≠ 0 by convert pow_ne_zero 2 h₂ using 1; norm_num).symm
  rw [fixed_prime_power 0 he (simple_at_prime 0 hd)]
  simp only [ellipticFactor, hp₂, false_and, ↓reduceIte]
  have h := complete_square_count 0 hp₂
  norm_num at h
  exact_mod_cast h.trans symbol_minus_four.symm

theorem fixed_order_three (he : 0 < e) :
    fixedCount 1 (p^e) = ellipticFactor 3 rootsThree p e := by
  by_cases hp₃ : p = 3
  · subst p
    by_cases h : 2 ≤ e
    · rw [fixed_empty_of_dvd 1 (show 9 ∣ 3^e from pow_dvd_pow 3 h)
        (by simpa [fixedForm] using ramified_stops.2)]
      simp [ellipticFactor,h]
    · have := show e = 1 by omega
      subst e
      rw [pow_one, fixedCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
  simp only [ellipticFactor, hp₃, false_and, ↓reduceIte]
  by_cases hp₂ : p = 2
  · subst p
    exact (fixed_empty_of_dvd 1 (dvd_pow_self 2 he.ne')
      (by simpa [fixedForm] using dyadic_three.2)).trans dyadic_three.1.symm
  have h₃ : (3 : ZMod p) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero p 3 hp₃
  have hd : ((1 : ℕ) : ZMod p)^2 ≠ 4 := by
    intro t
    push_cast at t
    apply h₃
    linear_combination -t
  rw [fixed_prime_power 1 he (simple_at_prime 1 hd)]
  have h := complete_square_count 1 hp₂
  norm_num at h
  exact_mod_cast h.trans (symbol_minus_three hp₂).symm

theorem fixed_lines (n : ℕ) (hn : 0 < n) :
    fixedCount 0 n = nuTwo n ∧ fixedCount 1 n = nuThree n := by
  unfold nuTwo nuThree
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    rw [assemble_one, assemble_one]
    constructor <;> rw [fixedCount, Nat.card_eq_fintype_card, Fintype.card_subtype] <;> decide +kernel
  | prime_pow_mul a r k hr hd hk ih =>
    have : Fact r.Prime := ⟨hr⟩
    have ha : a ≠ 0 := by intro t; exact hd (t ▸ dvd_zero _)
    have hc := (hr.coprime_iff_not_dvd.mpr hd).pow_left k
    obtain ⟨h₂,h₃⟩ := ih (Nat.pos_of_ne_zero ha)
    rw [fixed_crt 0 hc, fixed_crt 1 hc, h₂, h₃, fixed_order_two hk, fixed_order_three hk,
      assemble_mul _ (pow_ne_zero _ hr.ne_zero) ha hc,
      assemble_mul _ (pow_ne_zero _ hr.ne_zero) ha hc, assemble_power _ hr hk,
      assemble_power _ hr hk]
    exact ⟨rfl,rfl⟩

#print axioms complete_square_count
#print axioms simple_at_prime
#print axioms fixed_order_two
#print axioms fixed_order_three
#print axioms fixed_lines
end EffectiveModularCurvesAndIsogenies
