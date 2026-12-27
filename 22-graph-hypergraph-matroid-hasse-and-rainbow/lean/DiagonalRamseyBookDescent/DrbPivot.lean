import Mathlib
import DiagonalRamseyBookDescent.DrbPeak

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {V : Type} {n m e : ℕ} {X Y : Finset V} {A : V → V → ℝ} {w : V → ℝ}

theorem tiltCost (hn : 0 < n) {h p q : ℝ} (hh : 1 < h) (hp : 0 < p) (hq : p ≤ q) :
    ∃ t : ℝ, 0 ≤ t ∧ t^n-1 = (h^n-1)*(p/q) ∧
      1+(t^(n+1)-1)*q ≤ 1+(h^(n+1)-1)*p := by
  have q0 := hp.trans_le hq
  have h0 := zero_lt_one.trans hh
  let c := p/q
  have cp : 0 ≤ c := (div_pos hp q0).le
  have cd : 0 ≤ 1-c := sub_nonneg.mpr ((div_le_one q0).mpr hq)
  let a := c*h^n + (1-c)*1
  have a0 : 0 ≤ a := by unfold a; positivity
  let t := a ^ ((n:ℝ)⁻¹)
  have t0 : 0 ≤ t := Real.rpow_nonneg a0 _
  have tn : t^n = a := Real.rpow_inv_natCast_pow a0 hn.ne'
  let r := ((n+1:ℕ):ℝ) / n
  have r1 : 1 ≤ r := (one_le_div (by positivity : (0:ℝ)<n)).mpr (by push_cast; linarith)
  have nr : (n:ℝ)*r = ((n+1:ℕ):ℝ) := by unfold r; field_simp
  have cv := (convexOn_rpow r1).2 (show h^n ∈ Set.Ici (0:ℝ) from pow_nonneg h0.le _)
    (show (1:ℝ) ∈ Set.Ici 0 from (zero_le_one : (0:ℝ) ≤ 1)) cp cd (by ring)
  simp only [smul_eq_mul,Real.one_rpow] at cv
  change a^r ≤ _ at cv
  rw [← tn, ← Real.rpow_natCast_mul t0, ← Real.rpow_natCast_mul h0.le, nr,
    Real.rpow_natCast,Real.rpow_natCast] at cv
  refine ⟨t,t0,by rw [tn]; unfold a c; ring,?_⟩
  have cq : c*q = p := div_mul_cancel₀ _ q0.ne'
  have b := mul_le_mul_of_nonneg_right cv q0.le
  rw [show (c*h^(n+1)+(1-c)*1)*q = p*h^(n+1)+(q-p) by rw [← cq]; ring] at b
  linarith only [b]

def centered (R : V → V → Prop) [DecidableRel R] (p : ℝ) (i j : V) : ℝ :=
  (if R i j then 1 else 0) - p

theorem pivotExists [DecidableEq V] (hn : 0 < n) (deg : m+1 = (n+1)*(e+1)) (R : V → V → Prop) [DecidableRel R]
    (p : ℝ) (hw : 0 ≤ w) (h1 : mass n Y w = 1)
    (hm : ∀ v : V → ℝ, 0 ≤ v → energy m X (row n (centered R p) Y v) ≤
      mass n Y v ^ (n*(e+1)) * energy m X (row n (centered R p) Y w))
    (hF : 0 < energy m X (row n (centered R p) Y w)) :
    ∃ i ∈ X, p < mass n (Y.filter (R i)) w := by
  let f := row n (centered R p) Y w
  let d := fun j => pairing m X f (fun i => centered R p i j)
  have iden : ∀ j ∈ Y, w j ^ (n+1) * d j = w j * (w j ^ (n+1) * energy m X f) := by
    intro j hj
    have a := peakBalance hn deg (fun y => y = j) hw h1 hm
    rw [show (Y.filter fun y => y = j) = {j} by ext y; simp; grind] at a
    change pairing m X f (row n (centered R p) {j} w) = mass n {j} w * energy m X f at a
    rw [show pairing m X f (row n (centered R p) {j} w) = w j ^ n * d j by
      simp only [d, pairing, row, Finset.sum_singleton, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring] at a
    simp only [mass, Finset.sum_singleton] at a
    rw [← a, pow_succ]
    ring
  obtain ⟨j,hj,hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (f := fun j => w j ^ (n+1)) (s := Y) (show mass n Y w ≠ 0 by rw [h1]; norm_num)
  have wp : 0 < w j := lt_of_le_of_ne (hw j) (fun e => hj0 (by rw [← e]; simp))
  have pos : 0 < ∑ y ∈ Y, w y ^ (n+1) * d y := by
    apply Finset.sum_pos'
    · intro y hy
      rw [iden y hy]
      exact mul_nonneg (hw y) (mul_nonneg (pow_nonneg (hw y) _) hF.le)
    · exact ⟨j,hj,by rw [iden j hj]; exact mul_pos wp (mul_pos (pow_pos wp _) hF)⟩
  simp only [d, pairing, Finset.mul_sum] at pos
  rw [Finset.sum_comm] at pos
  by_contra! ha
  apply pos.not_ge
  apply Finset.sum_nonpos
  intro i hi
  calc
    _ = (max (f i) 0)^m * (mass n (Y.filter (R i)) w - p * mass n Y w) := by
      simp only [mass, centered, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by split <;> ring
    _ ≤ 0 := by rw [h1,mul_one]; exact mul_nonpos_of_nonneg_of_nonpos
                  (by positivity) (sub_nonpos.mpr (ha i hi))

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.tiltCost
#print axioms DiagonalRamseyBookDescent.pivotExists
