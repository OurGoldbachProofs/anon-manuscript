import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.RationalDoubling

def onCubic (A B C x y : ℚ) : Prop := y^2 = x^3+A*x^2+B*x+C

theorem tangentStep {A B C x y : ℚ} (h : onCubic A B C x y) (hy : y ≠ 0) :
    ∃ X Y : ℚ, onCubic A B C X Y ∧
    4*y^2*X = x^4-2*B*x^2-8*C*x+B^2-4*A*C := by
  let l := (3*x^2+2*A*x+B)/(2*y)
  let X := l^2-A-2*x
  have hl : 2*l*y = 3*x^2+2*A*x+B := by unfold l; field_simp
  have ht : l^2-A-2*x-X = 0 := sub_self _
  unfold onCubic at h
  refine ⟨X,l*(x-X)-y,?_,?_⟩
  · unfold onCubic
    linear_combination h - (x-X)*hl + (x-X)^2*ht
  · linear_combination (2*l*y+3*x^2+2*A*x+B)*hl - 4*(A+2*x)*h - 4*y^2*ht

def cubicNumerator (A B C u d : ℤ) := u^3+d*(A*u^2+B*u*d+C*d^2)

def doubleNumerator (A B C u d : ℤ) :=
  u^4+d*(-2*B*u^2*d-8*C*u*d^2+(B^2-4*A*C)*d^3)

theorem oddNumerator (a b c : ℤ) (ha : Odd a) (hb : Even b) (j : ℕ) :
    Odd (a^j+b*c) := ha.pow.add_even (hb.mul_right _)

theorem cubicFraction {A B C u d : ℤ} {x y : ℚ} (h : onCubic A B C x y)
    (hu : (u:ℚ) = x*d) : (cubicNumerator A B C u d : ℚ) = y^2*d^3 := by
  unfold cubicNumerator
  push_cast
  rw [hu,show y^2 = _ from h]
  ring

theorem liftDenominator {A B C u d : ℤ} {x y : ℚ} (h : onCubic A B C x y)
    (hu : (u:ℚ) = x*d) (ho : Odd u) (he : Even d) (hd : d ≠ 0) :
    ∃ X Y : ℚ, ∃ v z : ℤ, onCubic A B C X Y ∧ (v:ℚ) = X*z ∧
      Odd v ∧ Even z ∧ z ≠ 0 ∧ 2*d ∣ z := by
  have hq := cubicFraction h hu
  have hp : Odd (cubicNumerator A B C u d) := oddNumerator _ _ _ ho he 3
  have hn : cubicNumerator A B C u d ≠ 0 := by rw [Int.odd_iff] at hp;omega
  have hy : y ≠ 0 := by
    intro hz
    simp [hz,hn] at hq
  obtain ⟨X,Y,hc,hX⟩ := tangentStep h hy
  refine ⟨X,Y,doubleNumerator A B C u d,4*d*cubicNumerator A B C u d,hc,?_,
    oddNumerator _ _ _ ho he 4,?_,by positivity,?_⟩
  · unfold doubleNumerator
    push_cast
    rw [hu,hq]
    linear_combination -(d:ℚ)^4 * hX
  · exact (he.mul_left 4).mul_right _
  · exact ⟨2*cubicNumerator A B C u d,by ring⟩

theorem reducedDenominator {x : ℚ} {u d : ℤ} {j : ℕ} (h : (u:ℚ) = x*d)
    (ho : Odd u) (hd : (2:ℤ)^j ∣ d) : 2^j ∣ x.den := by
  have hc : u*x.den = x.num*d := by
    have ha := (div_eq_iff (by exact_mod_cast x.den_nz : (x.den:ℚ) ≠ 0)).mp (Rat.num_div_den x)
    have hb : (u:ℚ)*x.den = x.num*d := by rw [h,ha];ring
    exact_mod_cast hb
  have hn : Nat.Coprime 2 u.natAbs := by
    rw [Nat.coprime_two_left,Nat.odd_iff,Int.natAbs_emod_two,Int.odd_iff.mp ho]
    decide
  have ht : (2:ℤ)^j ∣ u*x.den := hc.symm ▸ dvd_mul_of_dvd_right hd _
  have hw := Int.natAbs_dvd_natAbs.mpr ht
  apply (hn.pow_left j).dvd_of_dvd_mul_left
  simpa [Int.natAbs_mul] using hw

def available (A B C : ℤ) (j : ℕ) : Prop :=
  ∃ x y : ℚ, ∃ u d : ℤ, onCubic A B C x y ∧ (u:ℚ) = x*d ∧
    Odd u ∧ Even d ∧ d ≠ 0 ∧ (2:ℤ)^j ∣ d

theorem arbitraryDepth {A B C : ℤ} (h : available A B C 0) (j : ℕ) :
    available A B C j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨x,y,u,d,he,hu,ho,hp,hd,hj⟩ := ih
    obtain ⟨X,Y,v,z,he',hu',ho',hp',hd',ht⟩ := liftDenominator he hu ho hp hd
    refine ⟨X,Y,v,z,he',hu',ho',hp',hd',dvd_trans ?_ ht⟩
    rw [pow_succ',mul_comm 2 d,mul_comm 2]
    exact mul_dvd_mul_right hj _

theorem infiniteAbscissae {A B C : ℤ} (h : available A B C 0) :
    {x : ℚ | ∃ y, onCubic A B C x y}.Infinite := by
  intro hf
  obtain ⟨j,hj⟩ := (hf.image Rat.den).bddAbove
  obtain ⟨x,y,u,d,he,hu,ho,_,_,hd⟩ := arbitraryDepth h j
  have hl : x.den ≤ j := hj ⟨x,⟨y,he⟩,rfl⟩
  exact (Nat.lt_two_pow_self (n := j)).not_ge
    ((Nat.le_of_dvd x.den_pos (reducedDenominator hu ho hd)).trans hl)

end EffectiveWaringAndMahler.RationalDoubling

#print axioms EffectiveWaringAndMahler.RationalDoubling.tangentStep
#print axioms EffectiveWaringAndMahler.RationalDoubling.oddNumerator
#print axioms EffectiveWaringAndMahler.RationalDoubling.cubicFraction
#print axioms EffectiveWaringAndMahler.RationalDoubling.liftDenominator
#print axioms EffectiveWaringAndMahler.RationalDoubling.reducedDenominator
#print axioms EffectiveWaringAndMahler.RationalDoubling.arbitraryDepth
#print axioms EffectiveWaringAndMahler.RationalDoubling.infiniteAbscissae
