import CondensedDeep.IdentityLayers
import Mathlib.NumberTheory.Bertrand

/-! One application of the nine-dimensional construction on a block
of arbitrary prescribed prime-power size. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

noncomputable section
namespace CondensedDeep.Blocks
open CondensedAnalytic.OperatorIdeals
open CondensedAnalytic.OperatorIdeals.C3

def width (q d : ℕ) := q * (2*d) + 103
def radix (s : ℕ) := s/18 + 1
def batch (d : ℕ) := 1000000*((d:ℝ)+2)*2^29
def price (d : ℕ) := 4*(2*(d:ℝ)+104)*batch d

variable {q d s e : ℕ}

lemma price_nn (d) : 0 ≤ price d := by unfold price batch; positivity

theorem width_bound {m : ℕ} (hm : m ≤ q^d) : m^2*3^64 < 2^width q d := by
  rw [width,pow_add,pow_mul]
  have h : m^2 ≤ (2^q)^(2*d) := by
    rw [mul_comm 2 d,pow_mul]
    exact Nat.pow_le_pow_left (hm.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _
  exact (Nat.mul_le_mul_right (3^64) h).trans_lt
    (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity))

theorem block (hq : 11 ≤ q) (hs : s ≤ d) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (a : ℝ),
      q^s ≤ Fintype.card D ∧ 0 ≤ a ∧ HalfCost (eye (ι := D)) a ∧
        a ≤ batch d*(q:ℝ)^((29:ℝ)/18*(s:ℝ)+30) := by
  have hq₀ : 0 < q := by omega
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq₀
  have hq'' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq₀
  obtain ⟨p,hp,hpq,hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (q^radix s) (by positivity)
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' : 11 ≤ p :=
    hq.trans ((Nat.le_self_pow (by unfold radix; omega) q).trans hpq.le)
  let k := q * radix s + 1
  have hk : p ≤ 2^k := by
    apply hp₂.trans
    rw [show k = _ from rfl,pow_succ,pow_mul,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hk' : (k:ℝ) ≤ ((d:ℝ)+2)*(q:ℝ) := by
    have h₀ : radix s ≤ d+1 := by unfold radix; omega
    have h₁ : k ≤ (d+2)*q := by unfold k; nlinarith only [Nat.mul_le_mul_left q h₀,hq]
    exact_mod_cast h₁
  obtain ⟨h₁,h₂⟩ := Further.fit hp' hk
  have hid := (Further.finite9 hp' h₁).mono (mul_le_mul_of_nonneg_right h₂ (by positivity))
  refine ⟨Further.Parameter p,inferInstance,inferInstance,(1000000*(k:ℝ)*(p:ℝ)^29),?_,by positivity,hid,?_⟩
  · rw [show Fintype.card (Further.Parameter p) = p^18 by simp [Further.Parameter,ZMod.card]]
    apply le_trans _ (Nat.pow_le_pow_left hpq.le _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq₀ (by unfold radix; omega)
  have hp₃ : (p:ℝ) ≤ 2*(q:ℝ)^(radix s) := by exact_mod_cast hp₂
  have hs' : (radix s:ℝ)*18 ≤ (s:ℝ)+18 := by
    exact_mod_cast (by unfold radix; omega : radix s*18 ≤ s+18)
  calc
    _ ≤ 1000000*(((d:ℝ)+2)*(q:ℝ))*(2*(q:ℝ)^(radix s))^29 := by gcongr
    _ = batch d * (q:ℝ)^((radix s:ℝ)*29+1) := by
      rw [Real.rpow_add hq'',Real.rpow_one,Real.rpow_mul hq''.le,Real.rpow_natCast,
        Real.rpow_ofNat]
      unfold batch
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq'
      (by linarith only [hs'])) (by unfold batch; positivity)

theorem cost (hq : 11 ≤ q) (hs : s ≤ d) {u : ℝ} (hu : 0 ≤ u) (e : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (a : ℝ),
      q^s ≤ Fintype.card D ∧ 0 ≤ a ∧ HalfCost (eye (ι := D)) a ∧
        (2*((q^e : ℕ):ℝ))^2 * (((width q d:ℝ)+1)*u) * a ≤
          price d * (q:ℝ)^(2*(e:ℝ)+(29:ℝ)/18*s+31) * u := by
  obtain ⟨D,ft,de,a,hD,ha,hi,he⟩ := block hq hs
  refine ⟨D,ft,de,a,hD,ha,hi,?_⟩
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hl : (width q d:ℝ)+1 ≤ (2*(d:ℝ)+104)*(q:ℝ) := by
    unfold width
    push_cast
    have : 11 ≤ (q:ℝ) := by exact_mod_cast hq
    linarith
  calc
    _ ≤ (2*((q^e : ℕ):ℝ))^2 * (((2*(d:ℝ)+104)*(q:ℝ))*u) *
          (batch d*(q:ℝ)^((29:ℝ)/18*(s:ℝ)+30)) := by gcongr
    _ = _ := by
      rw [Nat.cast_pow,show 2*(e:ℝ)+29/18*s+31 =
        (e:ℝ)*2 + 1 + (29/18*(s:ℝ)+30) by ring,
        Real.rpow_add hq₀ ((e:ℝ)*2+1),Real.rpow_add hq₀ ((e:ℝ)*2),Real.rpow_one,
        Real.rpow_mul hq₀.le,Real.rpow_natCast,Real.rpow_two]
      unfold price
      ring

end CondensedDeep.Blocks
