import TutteFlowBoundaryPotentialSystems.TfbPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

def doubleRim : Network (Fin 6) (Fin 15) where
  src := ![0,1,2,3,4,0,1,2,3,4,5,5,5,5,5]
  tgt := ![1,2,3,4,0,1,2,3,4,0,0,1,2,3,4]

theorem doubled_wheel_five : EdgeConnected doubleRim 5 := by
  intro s hi hj
  have h : allBits 6 (fun t => decide (mixed t → 5 ≤ cut doubleRim t)) = true := by
    decide +kernel
  exact (of_decide_eq_true (allBits_sound _ _ h s)) ⟨hi,hj⟩

theorem replace_incoming (b : ZMod 3) : b + 1 + 1 = b - 1 := by
  revert b
  decide

theorem root_five_options (d : ℤ) (out : ℕ) (h : out ≤ 5)
    (eq : d = 2 * (out : ℤ) - 5) (bal : 3 ∣ d) :
    (d = -3 ∧ out = 1) ∨ (d = 3 ∧ out = 4) := by omega

theorem minor_port_forced (z : ℤ) (spoke net : Fin 5 → ℤ)
    (hz : z ≠ 0) (hub : ∑ i, spoke i = -z) (conserve : ∑ i, net i = -z)
    (majority : ∀ i, net i = 3 * spoke i ∨ net i = -3 * spoke i) :
    ∃ i, net i = -3 * spoke i := by
  by_contra! absent
  have hm : ∀ i, net i = 3 * spoke i := fun i => (majority i).resolve_right (absent i)
  have he : (∑ i, net i) = 3 * ∑ i, spoke i := by
    simp only [hm, Finset.mul_sum]
  rw [hub, conserve] at he
  omega

theorem two_split_copies (a b x y : ℕ)
    (hx : 5 ≤ a+x) (hy : 5 ≤ a+(5-x))
    (hu : 5 ≤ b+y) (hv : 5 ≤ b+(5-y))
    (sx : x ≤ 5) (sy : y ≤ 5) : 6 ≤ a+b := by omega

theorem one_split_copy (a x y t : ℕ)
    (x5 : x ≤ 5) (y5 : y ≤ 5)
    (p : 5 ≤ a+x) (q : 5 ≤ a+(5-x))
    (left : 5 ≤ t+y) (right : 5 ≤ t+(5-y)) :
    5 ≤ a+t := by omega

theorem opposite_pairs (x : ℕ) (h : x ≤ 4) (bal : 3 ∣ 2*(x : ℤ) - 4) :
    x = 2 := by omega

theorem split_loss (m a b : ℕ)
    (hc : a+b = 4) (hx : 4 ≤ m+a) (hy : 4 ≤ m+b)
    (small : m < 4) (evenSides : a % 2 = 0) : a = 2 ∧ b = 2 ∧ 2 ≤ m := by
  omega

theorem two_bad_pairings_impossible (ab ac ad bc bd cd : ℕ)
    (a : 3 ≤ ab+ac+ad) (b : 3 ≤ ab+bc+bd)
    (c : 3 ≤ ac+bc+cd) (d : 3 ≤ ad+bd+cd)
    (m : ac+ad+bc+bd < 4) (n : ab+ad+bc+cd < 4) : False := by
  omega

end Tfb
