module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmFiniteTree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem z_shift {x : ℝ} (hx : ZNumber x) (n : ℕ) : ZNumber (orbit 3 2 x n) := by
  have hp := hx.1
  refine ⟨by unfold orbit; positivity,fun i => ?_⟩
  simpa only [frac,orbit,pow_add,mul_assoc] using hx.2 (n+i)

theorem translate_fraction {d i : ℕ} (hi : i ≤ d) (a : ℕ) (x : ℝ) :
    frac 3 2 (↑(2^d*a:ℕ) + x) i = frac 3 2 x i := by
  have he : orbit 3 2 (↑(2^d*a:ℕ) + x) i =
      ↑(2^(d-i)*a*3^i:ℕ) + orbit 3 2 x i := by
    unfold orbit
    push_cast
    rw [div_pow,show (2:ℝ)^d = 2^(d-i)*2^i by rw [← pow_add, Nat.sub_add_cancel hi]]
    field_simp
  unfold frac
  rw [he, Int.fract_natCast_add]

theorem residue_survives {x : ℝ} (hx : ZNumber x) (d : ℕ) :
    survives (⌊x⌋₊ % 2^d) d = true := by
  let r := ⌊x⌋₊ % 2^d
  let a := ⌊x⌋₊ / 2^d
  let z : ℝ := (r:ℝ) + Int.fract x
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hz : 0 ≤ z := by unfold z; positivity
  have he : (↑(2^d*a:ℕ):ℝ) + z = x := by
    have hd := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod ⌊x⌋₊ (2^d))
    rw [Nat.cast_add] at hd
    have hf : (⌊x⌋₊:ℝ) + Int.fract x = x := by
      simpa [whole,frac,orbit] using decomposition (p := 3) (q := 2) (n := 0) hx.1.le
    unfold z a r
    linarith
  apply (survives_iff _ _).mpr
  refine ⟨z,hz,(Nat.floor_eq_iff hz).mpr ?_,?_⟩
  · change (r:ℝ) ≤ z ∧ z < (r:ℝ)+1
    unfold z
    constructor <;> linarith
  · intro i hi
    rw [← translate_fraction hi a, he]
    exact hx.2 i

theorem finite_prefix_family (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/2) :
    prefixOK ((↑(2^d*1:ℕ):ℝ) + t / (3/2:ℝ)^d) d := by
  intro i hi
  rw [translate_fraction hi]
  unfold frac orbit
  push_cast
  have h : t / (3/2:ℝ)^d * (3/2:ℝ)^i < 1/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht'
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity) (by norm_num)
  rw [Int.fract_eq_self.mpr ⟨by positivity,by linarith⟩]
  exact h

end Iwm
