import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {V : Type} {n : ℕ} {X Y : Finset V} {A : V → V → ℝ} {w : V → ℝ}

def mass (n : ℕ) (Y : Finset V) (w : V → ℝ) : ℝ := ∑ j ∈ Y, (w j)^(n+1)

def row (n : ℕ) (A : V → V → ℝ) (Y : Finset V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Y, (w j)^n * A i j

def energy (n : ℕ) (X : Finset V) (f : V → ℝ) : ℝ :=
  ∑ i ∈ X, (max (f i) 0)^(n+1)

def pairing (n : ℕ) (X : Finset V) (f g : V → ℝ) : ℝ :=
  ∑ i ∈ X, (max (f i) 0)^n * g i

theorem tangentPower (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n : ℝ)+1)*x^n*y ≤ y^(n+1) + n*x^(n+1) := by
  by_cases h : x = 0
  · subst x
    cases n with
    | zero => simp
    | succ n => simp; positivity
  have hpos := lt_of_le_of_ne hx (Ne.symm h)
  have a := one_add_mul_le_pow (a := y / x - 1) (by have := div_nonneg hy hx; linarith) (n+1)
  rw [add_sub_cancel, div_pow] at a
  push_cast at a
  have b := (le_div_iff₀ (pow_pos hpos (n+1))).mp a
  rw [pow_succ] at b
  field_simp at b
  rw [pow_succ x]
  linarith

theorem pairSelf (hn : 0 < n) (X : Finset V) (f : V → ℝ) :
    pairing n X f f = energy n X f := by
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total 0 (f i) with h | h
  · rw [max_eq_left h, pow_succ]
  · rw [max_eq_right h, zero_pow hn.ne', zero_pow (Nat.succ_ne_zero _), zero_mul]

theorem tangentEnergy (n : ℕ) (X : Finset V) (f g : V → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((n : ℝ)+1)*r^n*pairing n X f g ≤ energy n X g + (n:ℝ)*r^(n+1)*energy n X f := by
  unfold energy pairing
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have a := tangentPower n (mul_nonneg hr (le_max_right (f i) 0)) (le_max_right (g i) 0)
  rw [mul_pow, mul_pow] at a
  calc
    _ ≤ ((n:ℝ)+1) * (r^n * (max (f i) 0)^n) * max (g i) 0 := by
      have hh := mul_le_mul_of_nonneg_left (le_max_left (g i) 0)
        (show 0 ≤ ((n:ℝ)+1) * (r^n * (max (f i) 0)^n) by positivity)
      linarith only [hh]
    _ ≤ _ := by linarith only [a]

theorem pairShift (n : ℕ) (X : Finset V) (f g : V → ℝ) (c : ℝ) :
    pairing n X f (fun i => f i + c * g i) =
      pairing n X f f + c * pairing n X f g := by
  simp only [pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem energyNonneg (n : ℕ) (X : Finset V) (f : V → ℝ) : 0 ≤ energy n X f :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem massNonneg (n : ℕ) (Y : Finset V) (hw : 0 ≤ w) : 0 ≤ mass n Y w :=
  Finset.sum_nonneg fun i _ => pow_nonneg (hw i) _

theorem energyScale (n : ℕ) (X : Finset V) (f : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    energy n X (fun i => c * f i) = c^(n+1) * energy n X f := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_pow, mul_max_of_nonneg _ _ hc, mul_zero]

theorem unitScale {m e : ℕ} (hm : m+1 = (n+1)*(e+1)) (A : V → V → ℝ) (X : Finset V) (hw : 0 ≤ w)
    (h : 0 < mass n Y w) :
    ∃ z ∈ Set.Icc (0 : V → ℝ) 1, mass n Y z = 1 ∧
      energy m X (row n A Y w) = mass n Y w ^ (n*(e+1)) * energy m X (row n A Y z) := by
  classical
  let c := (mass n Y w) ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)
  have cp : 0 < c := by unfold c; positivity
  have ce : c^(n+1) = mass n Y w := Real.rpow_inv_natCast_pow h.le (Nat.succ_ne_zero _)
  let z := fun j => if j ∈ Y then w j / c else 0
  have z0 : 0 ≤ z := by
    intro j
    simp only [z, Pi.zero_apply]
    split
    · exact div_nonneg (hw j) cp.le
    · exact le_rfl
  have z1 : z ≤ 1 := by
    intro j
    simp only [z, Pi.one_apply]
    split
    next hj =>
      apply (div_le_one cp).mpr
      apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) cp.le
      rw [ce]
      exact Finset.single_le_sum (f := fun i => w i ^ (n+1))
        (fun i _ => pow_nonneg (hw i) _) hj
    · exact zero_le_one
  refine ⟨z, ⟨z0, z1⟩, ?_, ?_⟩
  · unfold mass
    calc
      _ = ∑ i ∈ Y, w i ^ (n+1) / c^(n+1) := Finset.sum_congr rfl fun i hi => by
        simp only [z, hi, ↓reduceIte, div_pow]
      _ = 1 := by rw [← Finset.sum_div, ce]; exact div_self h.ne'
  · have eq : row n A Y w = fun i => c^n * row n A Y z i := by
      funext i
      unfold row
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [z, hj, ↓reduceIte, div_pow]
      field_simp
    rw [eq, energyScale m X _ (pow_nonneg cp.le _), ← pow_mul, hm,
      show n*((n+1)*(e+1)) = (n+1)*(n*(e+1)) by ring, pow_mul, ce]

theorem zeroMassRow (hn : 0 < n) (A : V → V → ℝ) (hw : 0 ≤ w) (h : mass n Y w = 0) :
    row n A Y w = fun _ => 0 := by
  funext i
  apply Finset.sum_eq_zero
  intro j hj
  have a : w j ^ (n+1) ≤ mass n Y w :=
    Finset.single_le_sum (f := fun x => w x ^ (n+1)) (fun x _ => pow_nonneg (hw x) _) hj
  rw [h] at a
  have b : w j = 0 := by
    by_contra hne
    exact (not_lt_of_ge a) (pow_pos (lt_of_le_of_ne (hw j) (Ne.symm hne)) _)
  rw [b, zero_pow hn.ne', zero_mul]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.tangentPower
#print axioms DiagonalRamseyBookDescent.pairSelf
#print axioms DiagonalRamseyBookDescent.tangentEnergy
#print axioms DiagonalRamseyBookDescent.pairShift
#print axioms DiagonalRamseyBookDescent.energyNonneg
#print axioms DiagonalRamseyBookDescent.massNonneg
#print axioms DiagonalRamseyBookDescent.energyScale
#print axioms DiagonalRamseyBookDescent.unitScale
#print axioms DiagonalRamseyBookDescent.zeroMassRow
