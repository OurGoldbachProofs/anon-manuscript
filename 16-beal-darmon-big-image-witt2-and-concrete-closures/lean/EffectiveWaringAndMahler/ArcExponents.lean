import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.ArcExponents

def highMoment (d : ℕ) := d*(d+1)

def lowMoment (d m : ℕ) := (d-m)*(d-m+1)

def strictSaving (d m s : ℕ) :=
  m*highMoment d + lowMoment d m < s*(m+1)

theorem weightedIdentity {d m : ℕ} (hm : m < d) :
    m*highMoment d + lowMoment d m =
      d*(d-1)*(m+1)+2*d+m*(m-1) := by
  unfold highMoment lowMoment
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ d from hm)
  rcases m with _ | m
  · rw [ha]; simp; ring
  · rw [ha,show m+1+1+a-1 = m+1+a by omega, show m+1+1+a-(m+1) = 1+a by omega]
    rw [Nat.add_sub_cancel]
    ring

theorem strictTest {d m s : ℕ} (hm : m < d) :
    strictSaving d m s ↔ d*(d-1)+(2*d+m*(m-1))/(m+1) < s := by
  unfold strictSaving
  rw [weightedIdentity hm]
  have he : (d*(d-1)*(m+1)+2*d+m*(m-1))/(m+1) =
      d*(d-1)+(2*d+m*(m-1))/(m+1) := by
    rw [add_assoc,add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < m+1),add_comm]
  rw [← he,Nat.div_lt_iff_lt_mul (by omega)]

theorem enoughForOuter {d m s : ℕ} (hm : m < d) (hs : strictSaving d m s) :
    d*(d-1)+2 < s := by
  rw [strictTest hm] at hs
  have h : 2 ≤ (2*d+m*(m-1))/(m+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  omega

/-- Certificate for the exact minimum. Write u=m+1. The inequalities
(u-1)u ≤ 2d+2 ≤ u(u+1) allow ties. -/
theorem rationalMinimum {d m j : ℕ}
    (hlo : m*(m+1) ≤ 2*d+2) (hhi : 2*d+2 ≤ (m+1)*(m+2)) :
    (2*d+m*(m-1))*(j+1) ≤ (2*d+j*(j-1))*(m+1) := by
  have he (x : ℕ) : x*(x-1)+x = x*x := by
    cases x with
    | zero => decide
    | succ x => rw [Nat.add_sub_cancel];ring
  rcases le_total m j with hj | hj
  · rcases hj.eq_or_lt with rfl | h
    · exact le_rfl
    have h1 : 2*d+2 ≤ (m+1)*(j+1) := hhi.trans (Nat.mul_le_mul_left _ (by omega))
    have ht := Nat.mul_le_mul_left (j-m) h1
    have hd : j = m + (j-m) := by omega
    nlinarith only [ht,congrArg (fun x => x*(m+1)) (he j),
      congrArg (fun x => x*(j+1)) (he m),
      congrArg (fun x => x*(2*d+2)) hd,congrArg (fun x => x*((m+1)*(j+1))) hd]
  · have h1 : (m+1)*(j+1) ≤ 2*d+2 ∨ m = j := by
      by_cases h : m = j
      · exact Or.inr h
      exact Or.inl ((Nat.mul_le_mul_left (m+1) (show j+1 ≤ m by omega)).trans
        (by rw [mul_comm];exact hlo))
    rcases h1 with h | rfl
    · have ht := Nat.mul_le_mul_left (m-j) h
      have hd : m = j + (m-j) := by omega
      nlinarith only [ht,congrArg (fun x => x*(m+1)) (he j),
        congrArg (fun x => x*(j+1)) (he m),
        congrArg (fun x => x*(2*d+2)) hd,congrArg (fun x => x*((m+1)*(j+1))) hd]
    · exact le_rfl

theorem integerChoice {d m : ℕ} (hm : m < d) :
    strictSaving d m (d*(d-1)+(2*d+m*(m-1))/(m+1)+1) :=
  (strictTest hm).mpr (Nat.lt_succ_self _)

end EffectiveWaringAndMahler.ArcExponents

#print axioms EffectiveWaringAndMahler.ArcExponents.weightedIdentity
#print axioms EffectiveWaringAndMahler.ArcExponents.strictTest
#print axioms EffectiveWaringAndMahler.ArcExponents.enoughForOuter
#print axioms EffectiveWaringAndMahler.ArcExponents.rationalMinimum
#print axioms EffectiveWaringAndMahler.ArcExponents.integerChoice
