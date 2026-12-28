import ZariskiCancellationCharZeroDimThree.ZczDLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

def UniformOn (F : kˣ → Derivation k A A) (a : A) : Prop := ∃ n : ℕ, ∀ t, (F t)^[n] a = 0

theorem uniform_add {F : kˣ → Derivation k A A} {a b : A}
    (ha : UniformOn F a) (hb : UniformOn F b) : UniformOn F (a+b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨m+n, fun t => ?_⟩
  rw [lnd_iterate_add, lnd_kill_later (hm t) (Nat.le_add_right m n),
    lnd_kill_later (hn t) (Nat.le_add_left n m), zero_add]

theorem uniform_mul {F : kˣ → Derivation k A A} {a b : A}
    (ha : UniformOn F a) (hb : UniformOn F b) : UniformOn F (a*b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact ⟨m+n+1, fun t => lnd_product_bound (lnd_kill_later (hm t) (Nat.le_succ _))
    (lnd_kill_later (hn t) (Nat.le_succ _))⟩

variable [CharZero k] [IsDomain A] {F : kˣ → Derivation k A A}

theorem limit_polynomial (h : Regular F) (p : Polynomial A) :
    ∃ q : Polynomial A, (∀ t, q.eval (scalar A t) = F t (p.eval (scalar A t))) ∧
      q.eval 0 = limitDerivation h (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, hu, hu0⟩ := hp
    obtain ⟨v, hv, hv0⟩ := hq
    refine ⟨u+v, fun t => ?_, ?_⟩
    · rw [Polynomial.eval_add, Polynomial.eval_add, map_add, hu, hv]
    · rw [Polynomial.eval_add, Polynomial.eval_add, map_add, hu0, hv0]
  | monomial n a =>
    obtain ⟨p, hp⟩ := h a
    refine ⟨p * Polynomial.X ^ n, fun t => ?_, ?_⟩
    · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_monomial,
        hp, Derivation.leibniz]
      have e : F t (scalar A t ^ n) = 0 := by
        rw [scalar, ← map_pow, Derivation.map_algebraMap]
      simp only [e, mul_zero, zero_add, smul_eq_mul, mul_comm]
    · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_monomial,
        ← limitDerivation_eval h hp]
      cases n with
      | zero => simp
      | succ n => simp

theorem limit_iterate (h : Regular F) (a : A) (n : ℕ) :
    ∃ p : Polynomial A, (∀ t, p.eval (scalar A t) = (F t)^[n] a) ∧
      p.eval 0 = (limitDerivation h)^[n] a := by
  induction n with
  | zero => exact ⟨Polynomial.C a, fun _ => Polynomial.eval_C, Polynomial.eval_C⟩
  | succ n ih =>
    obtain ⟨p, hp, hp0⟩ := ih
    obtain ⟨q, hq, hq0⟩ := limit_polynomial h p
    exact ⟨q, fun t => by rw [hq, hp, Function.iterate_succ_apply'],
      by rw [hq0, hp0, Function.iterate_succ_apply']⟩

/-- A bound uniform in the parameter but depending on the input passes to the limit. -/
theorem limit_isLND (h : Regular F) (hn : ∀ a, UniformOn F a) : IsLND (limitDerivation h) := by
  intro a
  obtain ⟨n, hna⟩ := hn a
  obtain ⟨p, hp, hp0⟩ := limit_iterate h a n
  have eq : p = 0 := scalar_ext (k := k) fun t => by rw [hp, hna, Polynomial.eval_zero]
  exact ⟨n, by rw [← hp0, eq, Polynomial.eval_zero]⟩

end ZariskiCancellationCharZeroDimThree.Danielewski
