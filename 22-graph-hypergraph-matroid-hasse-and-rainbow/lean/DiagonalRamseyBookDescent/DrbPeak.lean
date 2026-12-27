import Mathlib
import DiagonalRamseyBookDescent.DrbMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {V : Type} {n m e : ℕ} {X Y : Finset V} {A : V → V → ℝ} {w : V → ℝ}

theorem peakWeights (hn : 0 < n) (deg : m+1 = (n+1)*(e+1)) (X : Finset V) (A : V → V → ℝ)
    (hw : 0 ≤ w) (hm : 0 < mass n Y w) :
    ∃ z : V → ℝ, 0 ≤ z ∧ mass n Y z = 1 ∧
      ∀ v : V → ℝ, 0 ≤ v →
        energy m X (row n A Y v) ≤ mass n Y v ^ (n*(e+1)) * energy m X (row n A Y z) := by
  obtain ⟨y, hy, he, _⟩ := unitScale deg A X hw hm
  have hc : Continuous (mass n Y) := by unfold mass; fun_prop
  have hd : Continuous (fun t => energy m X (row n A Y t)) := by unfold energy row; fun_prop
  have hk := (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).inter_right
    (isClosed_eq hc (continuous_const (y := (1:ℝ))))
  obtain ⟨z, hz, hmax⟩ := hk.exists_isMaxOn ⟨y,hy,he⟩ hd.continuousOn
  refine ⟨z,hz.1.1,hz.2,fun v hv => ?_⟩
  rcases (massNonneg n Y hv).eq_or_lt with h | h
  · rw [zeroMassRow hn A hv h.symm, ← h, zero_pow (by positivity : n*(e+1) ≠ 0), zero_mul]
    simp [energy]
  obtain ⟨u, hu, hu1, hscale⟩ := unitScale deg A X hv h
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (hmax (show u ∈ _ from ⟨hu,hu1⟩)) (pow_nonneg h.le _)

def tilt (P : V → Prop) [DecidablePred P] (t : ℝ) (w : V → ℝ) (j : V) :=
  if P j then t * w j else w j

theorem tiltNonneg (P : V → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t)
    (hw : 0 ≤ w) : 0 ≤ tilt P t w := by
  intro j
  change 0 ≤ if P j then t * w j else w j
  split
  · exact mul_nonneg ht (hw j)
  · exact hw j

theorem tiltMass (n : ℕ) (P : V → Prop) [DecidablePred P] (Y : Finset V) (t : ℝ) (w : V → ℝ) :
    mass n Y (tilt P t w) = mass n Y w + (t^(n+1)-1) * mass n (Y.filter P) w := by
  unfold mass
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : P j <;> simp [tilt,h,mul_pow]
  ring

theorem tiltRow (n : ℕ) (A : V → V → ℝ) (P : V → Prop) [DecidablePred P]
    (Y : Finset V) (t : ℝ) (w : V → ℝ) :
    row n A Y (tilt P t w) = fun i =>
      row n A Y w i + (t^n-1) * row n A (Y.filter P) w i := by
  funext i
  unfold row
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : P j <;> simp [tilt,h,mul_pow]
  ring

theorem peakDerivative (hn : 0 < n) (deg : m+1 = (n+1)*(e+1)) (q F T : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → (m+1:ℝ)*(F+(t^n-1)*T) ≤
      (1+(t^(n+1)-1)*q)^(n*(e+1)) * F + m*F) : T = q*F := by
  let f : ℝ → ℝ := fun t =>
    (1+(t^(n+1)-1)*q)^(n*(e+1)) * F + m*F - (m+1:ℝ)*(F+(t^n-1)*T)
  have hmin : IsLocalMin f 1 := by
    have hz : f 1 = 0 := by simp [f]; ring
    change ∀ᶠ t in nhds (1:ℝ), f 1 ≤ f t
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [hz]
    exact sub_nonneg.mpr (h t ht.le)
  have d := hasDerivAt_id' (1:ℝ)
  have d1 := (((((d.pow (n+1)).sub_const 1).mul_const q).const_add 1).pow (n*(e+1))).mul_const F
  have d2 := ((((d.pow n).sub_const 1).mul_const T).const_add F).const_mul (m+1:ℝ)
  have de := hmin.hasDerivAt_eq_zero ((d1.add_const ((m:ℝ)*F)).sub d2)
  simp only [Pi.pow_apply, one_pow, sub_self, zero_mul, add_zero, mul_one, Nat.cast_add,
    Nat.cast_one] at de
  apply mul_left_cancel₀ (show (n:ℝ)*(m+1:ℝ) ≠ 0 by positivity)
  have dc : (m:ℝ)+1 = ((n:ℝ)+1)*((e:ℝ)+1) := by exact_mod_cast deg
  push_cast at de
  rw [dc] at de ⊢
  linarith only [de]

theorem peakBalance (hn : 0 < n) (deg : m+1 = (n+1)*(e+1)) (P : V → Prop) [DecidablePred P]
    (hw : 0 ≤ w) (h1 : mass n Y w = 1)
    (hm : ∀ v : V → ℝ, 0 ≤ v →
      energy m X (row n A Y v) ≤ mass n Y v ^ (n*(e+1)) * energy m X (row n A Y w)) :
    pairing m X (row n A Y w) (row n A (Y.filter P) w) =
      mass n (Y.filter P) w * energy m X (row n A Y w) := by
  apply peakDerivative hn deg
  intro t ht
  have a := tangentEnergy m X (row n A Y w) (row n A Y (tilt P t w)) zero_le_one
  have b := hm (tilt P t w) (tiltNonneg P ht hw)
  rw [tiltMass,h1] at b
  rw [one_pow, one_pow, mul_one, mul_one] at a
  rw [tiltRow, pairShift, pairSelf (by nlinarith : 0 < m)] at a
  rw [tiltRow] at b
  exact a.trans (add_le_add b le_rfl)

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.peakWeights
#print axioms DiagonalRamseyBookDescent.tiltNonneg
#print axioms DiagonalRamseyBookDescent.tiltMass
#print axioms DiagonalRamseyBookDescent.tiltRow
#print axioms DiagonalRamseyBookDescent.peakDerivative
#print axioms DiagonalRamseyBookDescent.peakBalance
