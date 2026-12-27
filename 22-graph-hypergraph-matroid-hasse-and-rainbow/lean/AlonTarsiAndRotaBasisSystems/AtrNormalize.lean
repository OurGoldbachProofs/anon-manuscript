import AlonTarsiAndRotaBasisSystems.AtrJet
import AlonTarsiAndRotaBasisSystems.AtrParity
import Mathlib.RingTheory.Binomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Jet

variable {X : Type*} [Fintype X] {n m p : ℕ}

theorem descending {w x : X → ℤ} (hw : silent w x n)
    (k r : ℕ) (h : k + r ≤ n) :
    (∑ b, w b * (descPochhammer ℤ k).eval (x b) * x b ^ r) = moment w x (k + r) := by
  induction k generalizing r with
  | zero => simp [moment]
  | succ k ih =>
    calc
      _ = (∑ b, w b * (descPochhammer ℤ k).eval (x b) * x b ^ (r+1)) -
          k * ∑ b, w b * (descPochhammer ℤ k).eval (x b) * x b ^ r := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [descPochhammer_succ_eval, pow_succ]
        ring
      _ = _ := by
        rw [ih _ (by omega), ih _ (by omega), hw (k + r) (by omega), mul_zero, sub_zero,
          show k + (r+1) = k + 1 + r by omega]

theorem integer_quotient {w x : X → ℤ} (hw : silent w x n) :
    moment w x n = (n.factorial : ℤ) * ∑ b, w b * Ring.choose (x b) n := by
  have h := descending hw n 0 le_rfl
  simp only [pow_zero, mul_one, Nat.add_zero, Polynomial.eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

abbrev Mask (n : ℕ) := Fin n → Fin n → Bool

def signs (T : Fin n → Finset (Fin n)) (b : Mask n) : ℤ :=
  ∏ i, Drisko.row ℤ (T i) (b i)

noncomputable def evalDet (b : Mask n) : ℤ := (Glynn.board ℤ b).det

theorem support_eq (T : Fin n → Finset (Fin n)) (d : ℕ) :
    moment (signs T) evalDet d = Drisko.coversSum d T :=
  (Drisko.coversSum_cast (R := ℤ) d T).symm.trans Int.cast_id

theorem support_silent (T : Fin n → Finset (Fin n)) (i : Fin n)
    (h : m ≤ (T i).card) : silent (signs T) evalDet m := by
  intro d hd
  rw [support_eq]
  exact Drisko.coversSum_zero T i (hd.trans_le h)

theorem support_digit (hp : p.Prime) (j : ℕ) (T : Fin n → Finset (Fin n)) (i : Fin n)
    (h : m ≤ (T i).card) :
    Drisko.coversSum m T = (p : ℤ) ^ depth p m j * digit p (signs T) evalDet m j :=
  (support_eq T m).symm.trans (tower hp j (support_silent T i h))

def rest (σ : Equiv.Perm (Fin (m + 2))) := Drisko.holes 1 σ

theorem rest_silent (σ : Equiv.Perm (Fin (m + 2))) : silent (signs (rest σ)) evalDet m := by
  apply support_silent _ 0
  change m ≤ (Drisko.remaining 0 (σ 0)).card
  by_cases h : σ 0 = 0
  · rw [h, Drisko.remaining_diag]; exact Nat.le_succ _
  exact (Drisko.remaining_card h).ge

noncomputable def normalizedSymbol (m : ℕ) : ℤ :=
  Drisko.pin (fun σ : Equiv.Perm (Fin (m+2)) =>
    (Equiv.Perm.sign σ : ℤ) * ∑ b, signs (rest σ) b * Ring.choose (evalDet b) m)

noncomputable def residue (p m j : ℕ) : ℤ :=
  Drisko.pin (fun σ : Equiv.Perm (Fin (m+2)) =>
    (Equiv.Perm.sign σ : ℤ) * digit p (signs (rest σ)) evalDet m j)

theorem pin_transfer (c : ℤ) (f : Equiv.Perm (Fin (m+2)) → ℤ)
    (hf : ∀ σ, moment (signs (rest σ)) evalDet m = c * f σ) :
    Drisko.pinned m = c * Drisko.pin (fun σ => (Equiv.Perm.sign σ : ℤ) * f σ) := by
  rw [Drisko.pinned, Drisko.pin, Drisko.pin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ 0 = 1
  · rw [ite_eq_left h, ite_eq_left h, Drisko.pair, Equiv.Perm.sign_one, Units.val_one, one_mul,
      ← support_eq, ← show rest σ = Drisko.holes 1 σ from rfl, hf σ, mul_left_comm]
  rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem pin_normal (m : ℕ) :
    Drisko.pinned m = (m.factorial : ℤ) * normalizedSymbol m :=
  pin_transfer _ _ (fun σ => integer_quotient (rest_silent σ))

theorem pin_jet (hp : p.Prime) (m j : ℕ) :
    Drisko.pinned m = (p : ℤ) ^ depth p m j * residue p m j :=
  pin_transfer _ _ (fun σ => tower hp j (rest_silent σ))

theorem jet_exact (hp : p.Prime) (m j : ℕ) :
    (p : ℤ) ^ depth p m j * residue p m j = (m.factorial : ℤ) * normalizedSymbol m :=
  (pin_jet hp m j).symm.trans (pin_normal m)

/-- This unit correction is essential even when the entire factorial valuation is removed. -/
theorem corrected (hp : p.Prime) {u : ℤ} {j : ℕ}
    (hu : (m.factorial : ℤ) = (p : ℤ) ^ depth p m j * u) :
    residue p m j = u * normalizedSymbol m := by
  apply mul_left_cancel₀ (pow_ne_zero (depth p m j) (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ) ≠ 0))
  rw [jet_exact hp, hu, mul_assoc]

end Atr.Jet

namespace Atr

noncomputable def normalized (n : ℕ) : ℤ :=
  imbalance (Fin n) / ((n.factorial : ℤ) * ((n-1).factorial : ℤ))

theorem normalized_factor {m : ℕ} (hm : Even m) :
    imbalance (Fin (m+2)) = ((m+2).factorial : ℤ) * ((m+1).factorial : ℤ) *
      ((-1)^((m+2)*(m+1)/2) * Jet.normalizedSymbol m) := by
  rw [janssen, Fintype.card_fin, symbol_eq, Drisko.pinned_factor hm, Jet.pin_normal,
    Nat.factorial_succ m, Nat.cast_mul, show m + 2 - 1 = m + 1 by omega]
  ring

theorem normalized_eq {m : ℕ} (hm : Even m) :
    normalized (m+2) = (-1)^((m+2)*(m+1)/2) * Jet.normalizedSymbol m := by
  unfold normalized
  rw [normalized_factor hm]
  exact Int.mul_ediv_cancel_left _ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

end Atr
