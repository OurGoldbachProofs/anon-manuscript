import Char2Symplectic.Orientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
variable {K I : Type*} [Field K]

/-- Divide each row of the cofactor response by its local scale.
The normalized weights have a common two-cycle product. -/
def orderedArc (b : I → I → K) (o i j : I) := b o i * b i j = b o j

theorem chooseArc {r a b c d e f : K} (nr : r ≠ 0)
    (h₁ : a*d = r) (h₂ : b*e = r) (h₃ : c*f = r)
    (h : a*b*c = r ∨ a*b*c = r^2) : a*b = f ∨ f*e = a := by
  have ne : c ≠ 0 := left_ne_zero_of_mul (h₃.symm ▸ nr : c*f ≠ 0)
  have nb : b ≠ 0 := left_ne_zero_of_mul (h₂.symm ▸ nr : b*e ≠ 0)
  have na : a ≠ 0 := left_ne_zero_of_mul (h₁.symm ▸ nr : a*d ≠ 0)
  rcases h with h|h
  · left
    apply mul_right_cancel₀ ne
    rw [h,mul_comm f,h₃]
  right
  apply mul_right_cancel₀ (mul_ne_zero na (mul_ne_zero nb ne))
  calc
    _ = a * ((b*e) * (c*f)) := by ring
    _ = a * (a*b*c) := by rw [h,h₂,h₃,pow_two]
    _ = _ := by ring

theorem notBoth {r : K} (b : I → I → K) {o i j : I}
    (ho : b o i ≠ 0) (h : b i j * b j i = r) (hr : r ≠ 1)
    (f : orderedArc b o i j) : ¬orderedArc b o j i := by
  intro g
  apply hr
  apply mul_left_cancel₀ ho
  rw [← h,← mul_assoc,show b o i * b i j = b o j from f,mul_one]
  exact g

/-- A directed triangle among the labels after the cut would have
product one. This rules out cyclic inconsistencies in every length. -/
theorem arcTransitive [CharP K 2] (b : I → I → K) {o i j k : I} {r : K}
    (hr : r ≠ 1) (hi : b o i ≠ 0)
    (tr : b i j*b j k*b k i = r ∨ b i j*b j k*b k i = r^2)
    (ij : orderedArc b o i j) (jk : orderedArc b o j k)
    (total : orderedArc b o i k ∨ orderedArc b o k i) : orderedArc b o i k := by
  refine total.resolve_right ?_
  intro ki
  have h : b i j*b j k*b k i = 1 := by
    apply mul_left_cancel₀ hi
    unfold orderedArc at ij jk ki
    rw [← mul_assoc,← mul_assoc,ij,jk,ki,mul_one]
  apply hr
  rcases tr with e|e
  · exact e.symm.trans h
  have z : (r-1)^2 = 0 := by
    rw [sub_sq,show (2 : K) = 0 from CharTwo.two_eq_zero,← e,h,one_pow]
    simp [CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (by by_contra hn; exact (pow_ne_zero 2 hn) z)

/-- Along a chain of forward arcs the normalized factors telescope. -/
theorem telescope (b : I → I → K) (o : I) (v : ℕ → I) (n : ℕ)
    (f : ∀ t < n, orderedArc b o (v t) (v (t+1))) :
    b o (v 0) * (∏ t ∈ Finset.range n, b (v t) (v (t+1))) = b o (v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,← mul_assoc,ih (fun t ht => f t (by omega))]
    exact f n (by omega)

theorem totalCycle (b : I → I → K) (o : I) (v : ℕ → I) (n : ℕ) (r : K)
    (close : b o (v n) * b (v n) o = r)
    (f : ∀ t < n, orderedArc b o (v t) (v (t+1))) :
    b o (v 0) * (∏ t ∈ Finset.range n, b (v t) (v (t+1))) * b (v n) o = r := by
  rw [telescope b o v n f,close]

open Polynomial

/-- At a fixed vertex the two endpoint losses and every omitted-site
loss together have exactly the budget of its local determinant. -/
theorem totalLoss {J : Type*} (s : Finset J) {x y m q : ℕ} (z : J → ℕ)
    (p δ a b : K[X]) (c : J → K[X]) (u : K) (hu : u ≠ 0)
    (hp : p ≠ 0) (hd : δ ≠ 0) (dp : p.natDegree = q)
    (dd : δ.natDegree + m = q+q)
    (da : a.natDegree+x = q) (db : b.natDegree+y = q)
    (dc : ∀ j ∈ s, (c j).natDegree+z j = q)
    (h : a*b*(∏ j ∈ s, c j) = C u * δ * p^s.card) :
    x+y+(∑ j ∈ s, z j) = m := by
  have hh := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hu) hd) (pow_ne_zero s.card hp)
  rw [← h] at hh
  have hab := left_ne_zero_of_mul hh
  have hprod := right_ne_zero_of_mul hh
  have e := congrArg natDegree h
  rw [natDegree_mul hab hprod,
    natDegree_mul (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab),
    natDegree_prod s c (Finset.prod_ne_zero_iff.mp hprod),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hu) hd) (pow_ne_zero s.card hp),
    natDegree_mul (C_ne_zero.mpr hu) hd,natDegree_C,natDegree_pow,dp] at e
  have sum := Finset.sum_eq_card_nsmul dc
  rw [Finset.sum_add_distrib,smul_eq_mul] at sum
  omega

end Char2Symplectic.Network
