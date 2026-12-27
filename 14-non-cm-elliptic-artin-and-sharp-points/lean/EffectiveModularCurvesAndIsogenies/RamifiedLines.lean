module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
/-- For the basis 1,t with t²-t+m=0, this is multiplication by 2t-1. -/
def differentMatrix {q : ℕ} (m : ZMod q) (x y : ZMod q) :=
  (-x-2*m*y, 2*x+y)

def differentLine (q : ℕ) : ZMod q →+ ZMod q × ZMod q where
  toFun x := (x,-2*x)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem line_injective (q : ℕ) : Function.Injective (differentLine q) :=
  fun _ _ e => congrArg Prod.fst e

theorem odd_different_kernel {q m : ℕ} (hd : 4*m = q+1) (x y : ZMod q) :
    differentMatrix (m : ZMod q) x y = (0,0) ↔ (x,y) ∈ (differentLine q).range := by
  have h : 4*(m : ZMod q) = 1 := by
    have t := congrArg (fun n : ℕ => (n : ZMod q)) hd
    simpa using t
  constructor
  · intro e
    have h' : 2*x+y = 0 := congrArg Prod.snd e
    refine ⟨x, Prod.ext rfl ?_⟩
    change -2*x = y
    linear_combination -h'
  · rintro ⟨z,e⟩
    have hx : z = x := congrArg Prod.fst e
    have hy : -2*z = y := congrArg Prod.snd e
    rw [← hx, ← hy]
    apply Prod.ext
    · change -z-2*(m : ZMod q)*(-2*z) = 0
      linear_combination z*h
    · change 2*z + -2*z = 0
      ring

theorem line_size (q : ℕ) [NeZero q] :
    Nat.card (differentLine q).range = q := by
  change Nat.card (Set.range (differentLine q)) = q
  rw [Nat.card_congr (Equiv.ofInjective (differentLine q) (line_injective q)).symm,
    Nat.card_eq_fintype_card, ZMod.card]

theorem conjugate_line {q : ℕ} (x : ZMod q) :
    (x + -2*x, -(-2*x)) = differentLine q (-x) := by
  change (x + -2*x, -(-2*x)) = (-x, -2*(-x))
  ext <;> ring

theorem order_stable_line {q m : ℕ} (hd : 4*m = q+1) (x a b : ZMod q) :
    (a*x-b*m*(-2*x), b*x + (a+b)*(-2*x)) = differentLine q ((a+2*b*m)*x) := by
  have h : 4*(m : ZMod q) = 1 := by
    have t := congrArg (fun n : ℕ => (n : ZMod q)) hd
    simpa using t
  apply Prod.ext
  · change a*x-b*m*(-2*x) = (a+2*b*m)*x
    ring
  · change b*x+(a+b)*(-2*x) = -2*((a+2*b*m)*x)
    linear_combination b*x*h

/-- In the even example t² = -2, the unit 1+t cannot preserve a free line. -/
theorem no_root_eight (s : ZMod 8) : s^2 ≠ -2 := by
  fin_cases s <;> decide +kernel

theorem no_cm_eight_line (x y a b s : ZMod 8) (primitive : a*x+b*y = 1)
    (hx : x-2*y = s*x) (hy : x+y = s*y) : False := by
  have e : ((s-1)^2+2)*y = 0 := by linear_combination -hx - (s-1)*hy
  have f : ((s-1)^2+2)*x = 0 := by linear_combination (s-1)*e + ((s-1)^2+2)*hy
  apply no_root_eight (s-1)
  linear_combination a*f + b*e - ((s-1)^2+2)*primitive

theorem class_degree_separation {d h f : ℕ} (hf : f*h*2 ≤ d) (hpos : 0 < f) :
    h ≤ d / 2 := by
  have : h ≤ f*h := Nat.le_mul_of_pos_left _ hpos
  omega

theorem prime_discriminant_restriction {q m : ℕ} (hq : q.Prime) (hm : 4*m = q+1) :
    q % 4 = 3 ∧ q ≠ 2 := by
  have := hq.two_le
  omega

#print axioms line_injective
#print axioms odd_different_kernel
#print axioms line_size
#print axioms conjugate_line
#print axioms order_stable_line
#print axioms no_root_eight
#print axioms no_cm_eight_line
#print axioms class_degree_separation
#print axioms prime_discriminant_restriction
end EffectiveModularCurvesAndIsogenies
