import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Incidence
open Finset
open scoped Classical

/-- The incidence core for plane and higher-span curves. The entries of W
are local intersection multiplicities on chosen branches. -/
theorem weighted_sections {P H : Type} [Fintype P] [Fintype H]
    (W : P → H → ℕ) (q d b k : ℕ)
    (hc : Fintype.card H = q * (q * k + 1) + 1)
    (hs : ∀ h, ∑ x, W x h ≤ b)
    (hp : ∀ x, q*k + 1 + (d-1)*k ≤ ∑ h, W x h)
    (hq : 4 ≤ q) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    Fintype.card P ≤ (q-1)*b := by
  let a := q*k + 1 + (d-1)*k
  have ht : Fintype.card P * a ≤ Fintype.card H * b := by
    have h := sum_le_sum (s := univ) (fun x _ => hp x)
    rw [sum_comm] at h
    simpa only [sum_const, card_univ, smul_eq_mul] using
      h.trans (sum_le_sum (s := univ) (fun y _ => hs y))
  have hm : Fintype.card H ≤ (q-1)*a := by
    rw [hc]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hq
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hk
    unfold a
    rw [hu, hv, hw, show 4+u-1 = 3+u by omega, show 3+v-1 = 2+v by omega]
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a by unfold a; omega)
  exact ht.trans ((Nat.mul_le_mul_right b hm).trans_eq (by ring))

/-- A degree-s minor vanishes at least s-r times along every branch
whose special value has rank at most r. -/
theorem residual_curve {n s b : ℕ} (hs : 4 ≤ s)
    (h : (s-2)*n ≤ s*b) : n ≤ 2*b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s-2 by omega)
  rw [← mul_assoc]
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- The residual degree in a three-dimensional invariant subspace is
0, 1, 2, or 3. In the last case use the rectangular determinantal bound. -/
theorem ternary_plane {n h : ℕ} (hh : h ≤ 3)
    (hc : h = 3 → n ≤ 6) (hb : h < 3 → n ≤ h*h) : n ≤ 2*h := by
  by_cases he : h = 3
  · exact he ▸ hc he
  exact (hb (by omega)).trans (Nat.mul_le_mul_right _ (by omega))

/-- A cluster of projective planes through one common line occupies
two more vector dimensions than the number of planes. -/
theorem cluster {q m : ℕ} (hq : 2 ≤ q) :
    m*q^2 + q + 1 ≤ (q-1)^2*m + (2*q-1)*(m+2) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hq
  rw [hu, show 2+u-1=1+u by omega, show 2*(2+u)-1=3+2*u by omega]
  ring_nf
  omega

/-- Compare all residual surface estimates for the radius-three argument.
The difficult case comes from two cubic sections after a common factor. -/
theorem residual_surface {q b c n : ℕ} (hq : 5 ≤ q)
    (hc : 3*c ≤ 8*b) (hn : n ≤ (q+1)*c) :
    n ≤ (q-1)^2*b := by
  have e : 8*(q+1) ≤ 3*(q-1)^2 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq
    rw [hv, show 5+v-1=4+v by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  calc
    _ ≤ 3 * ((q+1)*c) := Nat.mul_le_mul_left _ hn
    _ = (q+1)*(3*c) := by ring
    _ ≤ (q+1)*(8*b) := Nat.mul_le_mul_left _ hc
    _ = 8*(q+1)*b := by ring
    _ ≤ _ := (Nat.mul_le_mul_right b e).trans_eq (by ring)

end TensorRigidity.Incidence
