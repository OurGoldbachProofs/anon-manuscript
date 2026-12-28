import ZariskiCancellationCharZeroDimThree.ZczLDegree
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A}

/-- Remove the factor d from the Wronskian of N and d². -/
def reducedWronskian (D : Derivation k A A) (N d : A) : A :=
  2 * (N * D d) - D N * d

theorem lnd_iterate_sub (n : ℕ) (x y : A) :
    (D^[n]) (x - y) = (D^[n]) x - (D^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

theorem lnd_two_constant (D : Derivation k A A) : D 2 = 0 := by
  simpa only [Nat.cast_ofNat] using D.map_natCast 2

theorem reducedWronskian_bound {N d : A} {r : ℕ}
    (hN : D (D N) = 0) (hd : HasLndOrder D d (r + 1)) :
    (D^[r + 1 + 1]) (reducedWronskian D N d) = 0 := by
  have hk : (D^[1 + 1]) N = 0 := hN
  have ht := lnd_product_bound hk (lndOrder_drop hd).2
  rw [Nat.add_comm 1 r] at ht
  rw [reducedWronskian, lnd_iterate_sub, lnd_iterate_mul_const D (lnd_two_constant D),
    ht, lnd_iterate_mul_const D hN, hd.2, mul_zero, mul_zero, sub_self]

/-- Multiplicity two in the first factor and three in the second produce
the divisor a b² of the reduced Wronskian. -/
theorem reducedWronskian_dvd (D : Derivation k A A) (a b d : A) :
    a * b ^ 2 ∣ reducedWronskian D (d ^ 2 + a ^ 2 * b ^ 3) d := by
  refine ⟨2 * a * b * D d - d * (2 * b * D a + 3 * a * D b), ?_⟩
  simp only [reducedWronskian, map_add, D.leibniz, D.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul]
  ring

end ZariskiCancellationCharZeroDimThree
