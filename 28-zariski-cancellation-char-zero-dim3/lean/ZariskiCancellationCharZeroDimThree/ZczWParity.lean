import ZariskiCancellationCharZeroDimThree.ZczWRescale
import ZariskiCancellationCharZeroDimThree.ZczUCusp
import ZariskiCancellationCharZeroDimThree.ZczUDescend

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k : Type} [Field k] [CharZero k]
variable {D : Derivation k (Cubic.Three k) (Cubic.Three k)}
variable {E : Derivation k (R k) (R k)} {e : ℕ}

theorem sign_rescale (he : Rescale e D E) (b : R k) :
    dil (-1 : kˣ) (E b) = (-1 : R k)^e * E (dil (-1 : kˣ) b) := by
  rw [rescale_shift he]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]

theorem sign_X (k : Type) [Field k] :
    dil (-1 : kˣ) (X k) = - X k := by
  simp
  ring

theorem even_sign {S : Type} [CommRing S] (h : Even e) : (-1 : S)^e = 1 := h.neg_one_pow
theorem odd_sign {S : Type} [CommRing S] (h : Odd e) : (-1 : S)^e = -1 := h.neg_one_pow

theorem cusp_limit (he : Rescale e D E) {F : Derivation k (B k) (B k)} (hf : IsLND F)
    (hs : ∀ a, spec k (E a) = F (spec k a)) (b : B k) : F b = 0 := by
  let : IsDomain (B k) := domainB k
  let : CharZero (B k) := Algebra.charZero_of_charZero k (B k)
  have hz : F (z k) = 0 := by
    have h := rescale_top he
    rw [hs, spec_Z] at h
    exact lnd_self_divides hf h
  have hc : F (x k) = 0 ∧ F (y k) = 0 ∧ F (t k) = 0 := by
    rcases Nat.even_or_odd e with ev | od
    · have h := odd_dvd (b := E (X k)) (by
        rw [sign_rescale he, sign_X, map_neg, show (-1 : R k)^e = 1 from even_sign (S := R k) ev, one_mul])
      rw [hs, spec_X] at h
      have hx := lnd_self_divides hf h
      exact ⟨hx, cusp_fixed_axis hf (x_ne k) (y_ne k) (z_ne k) (t_ne k) (relB k) hz hx⟩
    · have sign (a : R k) : dil (-1 : kˣ) (E a) = - E (dil (-1 : kˣ) a) := by
        rw [sign_rescale he, show (-1 : R k)^e = -1 from odd_sign (S := R k) od]
        ring
      have h2 := odd_dvd (b := E (E (X k))) (by rw [sign, sign, sign_X, map_neg, neg_neg, map_neg, map_neg])
      have h1 := odd_dvd (b := E (Y k)) (by rw [sign, dil_Y])
      have h3 := odd_dvd (b := E (E (E (Y k)))) (by
        rw [sign, sign, sign, dil_Y, map_neg, neg_neg, map_neg, map_neg])
      simp only [hs, spec_X, spec_Y] at h2 h1 h3
      exact cusp_rigid_two_tests hf (x_ne k) (y_ne k) (z_ne k) (t_ne k) (relB k) hz h2 h1 h3
  refine inductionB k (fun a => F a = 0) F.map_algebraMap hc.1 hc.2.1 hz hc.2.2 ?_ ?_ b
  · intro a c ha hb
    rw [map_add, ha, hb, zero_add]
  · intro a c ha hb
    rw [F.leibniz, ha, hb, smul_zero, smul_zero, zero_add]

end

end ZariskiCancellationCharZeroDimThree.Rees
