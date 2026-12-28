import ZariskiCancellationCharZeroDimThree.ZczLBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- At the sum of two upper order bounds only one binomial term survives.
The formula holds even if the binomial coefficient vanishes in the ring. -/
theorem lnd_top_product {D : Derivation k A A} {m n : ℕ} {a b : A}
    (ha : (D^[m + 1]) a = 0) (hb : (D^[n + 1]) b = 0) :
    (D^[m + n]) (a * b) = ((m + n).choose m : A) * ((D^[m]) a * (D^[n]) b) := by
  induction m generalizing n a b with
  | zero =>
    change D a = 0 at ha
    rw [Nat.zero_add, lnd_iterate_mul_const D ha, Nat.choose_zero_right,
      Nat.cast_one, one_mul]
    rfl
  | succ m ih =>
    induction n generalizing b with
    | zero =>
      change D b = 0 at hb
      rw [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_comm a b,
        lnd_iterate_mul_const D hb, mul_comm b]
      rfl
    | succ n jh =>
      have hda : (D^[m + 1]) (D a) = 0 := by
        rw [← Function.iterate_succ_apply]
        exact ha
      have hdb : (D^[n + 1]) (D b) = 0 := by
        rw [← Function.iterate_succ_apply]
        exact hb
      rw [Nat.add_succ, Function.iterate_succ_apply, D.leibniz, smul_eq_mul, smul_eq_mul,
        lnd_iterate_add, jh hdb, mul_comm b (D a), Nat.succ_add, ← Nat.add_succ,
        ih hda hb, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]

theorem lnd_product_bound {D : Derivation k A A} {m n : ℕ} {a b : A}
    (ha : (D^[m + 1]) a = 0) (hb : (D^[n + 1]) b = 0) :
    (D^[m + n + 1]) (a * b) = 0 := by
  rw [Nat.add_assoc, lnd_top_product ha (lnd_kill_later hb (Nat.le_succ _)), hb,
    mul_zero, mul_zero]

theorem lnd_add_killed {D : Derivation k A A} {a b : A}
    (ha : ∃ m : ℕ, (D^[m]) a = 0) (hb : ∃ n : ℕ, (D^[n]) b = 0) :
    ∃ r : ℕ, (D^[r]) (a + b) = 0 := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact ⟨m + n, by rw [lnd_iterate_add, lnd_kill_later hm (Nat.le_add_right m n),
    lnd_kill_later hn (Nat.le_add_left n m), add_zero]⟩

theorem lnd_mul_killed {D : Derivation k A A} {a b : A}
    (ha : ∃ m : ℕ, (D^[m]) a = 0) (hb : ∃ n : ℕ, (D^[n]) b = 0) :
    ∃ r : ℕ, (D^[r]) (a * b) = 0 := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact ⟨_, lnd_product_bound (lnd_kill_later hm (Nat.le_succ _))
    (lnd_kill_later hn (Nat.le_succ _))⟩

end ZariskiCancellationCharZeroDimThree
