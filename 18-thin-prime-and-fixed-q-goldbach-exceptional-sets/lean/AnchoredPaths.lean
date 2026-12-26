import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AnchoredPaths

theorem oriented_walks {ι : Type} (s : Finset ι) (a : ι → ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ a i j) (sym : ∀ i j, a i j = a j i)
    (d : ι → ℝ) (d0 : ℝ) (hd : ∀ i ∈ s, d0 ≤ d i) :
    d0 ^ 2 * (∑ i ∈ s, ∑ j ∈ s, a i j) ≤
      ∑ i ∈ s, ∑ j ∈ s, a i j * (d i * d j) ∨ d0 < 0 := by
  rcases lt_or_ge d0 0 with h0|h0
  · exact Or.inr h0
  left
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_comm, sym i j, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hd i hi) (hd j hj) h0 (h0.trans (hd i hi))) (h j hj i hi)

theorem oriented_gcd {A B C Z : ℕ} (h : Nat.gcd B C ≤ Nat.gcd Z A) :
    ∃ v, A = Nat.gcd Z A * v ∧ Nat.gcd B C * v ≤ A ∧ Nat.gcd Z A ∣ Z := by
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right Z A
  refine ⟨v,hv,?_,Nat.gcd_dvd_left Z A⟩
  exact (Nat.mul_le_mul_right v h).trans hv.ge

theorem last_denominator {e t v f d b n : ℕ} (cop : Nat.Coprime e b)
    (eq : d*v*f*b+e*t=e*n) : e ∣ d*v*f := by
  have he : e ∣ d*v*f*b := by
    have h₁ : e ∣ d*v*f*b+e*t := eq.symm ▸ dvd_mul_right e n
    exact (Nat.dvd_add_iff_left (dvd_mul_right e t)).mpr h₁
  exact cop.dvd_of_dvd_mul_right he

theorem retained_width {a m b r p d₁ d₂ d q z : ℝ}
    (c₁ : r-a+p/2 ≤ b-d₁) (c₂ : r-a+p/2 ≤ r-m-d₂)
    (d₃ : d-q ≤ d₁+d₂) (hq : q ≤ p) (hp : 0 ≤ p) (hb : b ≤ r)
    (hn : 0 ≤ d₂) (width : z ≤ p+r+m-b+(d-q)) :
    m+d ≤ 2*a ∧ 2*m ≤ 2*a ∧ z ≤ 2*a := by
  constructor
  · linarith
  constructor <;> linarith

theorem anchored_balance {R L M H D I F Z : ℝ}
    (count : R ≤ 3*L+(M+H-Z)+I+F+D-(M+H))
    (orientation : F ≤ Z) (small : I ≤ M) (slope : 2*M ≤ D) :
    2*R ≤ 6*L+3*D := by linarith

theorem layer_integral {v z r R : ℝ} (hv : v ≤ 3/80)
    (hz : z ≤ 2*v) (hr : 1/2-12*v ≤ r)
    (branch : R ≤ 3*(2*v-z)+3*(z-r) ∨
      R ≤ 3*(2*v-z)+10*(z-r)-7/40) :
    3-4*v+R ≤ 3-3/40 := by
  rcases branch with h | h <;> linarith

theorem arcs {s : ℝ} (hs : s < 3/80) :
    7/8 + 7/80 < 1-s ∧ 3/4 + 7/40 + s < 1-s ∧ 24*s < 1 := by
  constructor
  · linarith
  constructor <;> linarith

end AnchoredPaths

#print axioms AnchoredPaths.oriented_walks
#print axioms AnchoredPaths.oriented_gcd
#print axioms AnchoredPaths.last_denominator
#print axioms AnchoredPaths.retained_width
#print axioms AnchoredPaths.anchored_balance
#print axioms AnchoredPaths.layer_integral
#print axioms AnchoredPaths.arcs
