import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GraphMatroidFrontier
open Nat

theorem threeCycles (p a b c s t m : ℤ)
    (hp : m ∣ p*a) (hs : m ∣ s) (ht : m ∣ t)
    (h : -p*a + p^2*b - p^3*c + s = 0) :
    -2*p*a + 4*p^2*b - 8*p^3*c + t ≡ -4*p^3*c [ZMOD m] := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hs
  obtain ⟨k,hk⟩ := ht
  rw [Int.modEq_iff_dvd]
  refine ⟨-2*i+4*j-k,?_⟩
  linear_combination -4*h-2*hi+4*hj-hk

theorem voltage (p n d u : ℤ) (m : ℕ) (h : n = p*d) :
    (p-2)*n^m + 2*(n-p^2*u)^m =
      p^m * ((p-2)*d^m + 2*(d-p*u)^m) := by
  rw [h,show p*d-p^2*u = p*(d-p*u) by ring,mul_pow,mul_pow]
  ring

theorem firstDigit (p d u : ℤ) (m : ℕ) :
    (d-p*u)^(m+1) ≡ d^(m+1) - (m+1:ℤ)*p*u*d^m [ZMOD p^2] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (d-p*u)]
    apply (ih.mul_right _).trans
    rw [Int.modEq_iff_dvd]
    refine ⟨-((m:ℤ)+1)*u^2*d^m,?_⟩
    push_cast
    ring

theorem mixedTrace {R : Type} [Ring R] (tr : R → ℤ) (p : ℤ)
    (cyc : ∀ a b, tr (a*b) = tr (b*a)) (N T : R)
    (relation : ∀ w, tr (T*w) ≡ tr (N*w) [ZMOD p^3]) :
    tr (T*N*T*N) ≡ tr (N^4) [ZMOD p^3] := by
  rw [mul_assoc,mul_assoc]
  apply (relation _).trans
  rw [← mul_assoc,cyc _ (T*N),mul_assoc]
  apply (relation _).trans
  rw [show N^4 = N*(N*(N*N)) by simp [pow_succ,mul_assoc]]


theorem traceDigit (p d w s r t : ℤ)
    (dim : d ≡ p^2*w [ZMOD p^3]) (one : 2*s ≡ d [ZMOD p^3])
    (rec4 : r ≡ -3*d-4*s [ZMOD p^3]) (mixed : t ≡ r [ZMOD p^3]) :
    t ≡ -5*p^2*w [ZMOD p^3] := by
  apply (mixed.trans rec4).trans
  calc
    _ = -3*d + -2*(2*s) := by ring
    _ ≡ -3*d + -2*d [ZMOD p^3] := (one.mul_left (-2)).add_left _
    _ = -5*d := by ring
    _ ≡ -5*(p^2*w) [ZMOD p^3] := dim.mul_left _
    _ = _ := by ring

theorem coefficient (p : ℕ) [Fact p.Prime] (w t : ℤ)
    (ht : t ≡ -5*(p:ℤ)^2*w [ZMOD (p:ℤ)^3]) :
    -((p.factorial : ℤ)^4)*t ≡ 5*(p:ℤ)^6*w [ZMOD (p:ℤ)^7] := by
  have h : ((p-1).factorial : ℤ) ≡ -1 [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hf : (p.factorial : ℤ) = p*((p-1).factorial:ℤ) := by
    exact_mod_cast (show p.factorial = p*(p-1).factorial by
      simpa [Nat.sub_add_cancel (Fact.out : Nat.Prime p).pos] using Nat.factorial_succ (p-1))
  rw [hf]
  obtain ⟨a,ha⟩ := (h.pow 4).dvd
  obtain ⟨u,hu⟩ := ht.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨5*a*w-((p-1).factorial : ℤ)^4*u,?_⟩
  linear_combination 5*(p:ℤ)^6*w*ha-(p:ℤ)^4*((p-1).factorial : ℤ)^4*hu

theorem centralFactor (p : ℕ) : ((2*p).factorial : ℤ) =
    ((2*p).choose p : ℤ) * (p.factorial : ℤ)^2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2*p by omega)
  rw [show 2*p-p=p by omega, mul_assoc,← sq] at h
  exact_mod_cast h.symm

theorem reduceEquality (p : ℕ) (pos : 0 < p) (D t : ℤ)
    (eq : ((2*p).factorial : ℤ) * ((2*p-1).factorial : ℤ) * D = (p.factorial : ℤ)^4*t) :
    ((2*p).choose p : ℤ)^2*D = 2*(p:ℤ)*t := by
  have h : ((2*p).factorial : ℤ) = 2*(p:ℤ)*((2*p-1).factorial : ℤ) := by
    exact_mod_cast (show (2*p).factorial = 2*p*(2*p-1).factorial by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2*p)] using Nat.factorial_succ (2*p-1))
  have hh : ((2*p).factorial : ℤ)^2*D = 2*(p:ℤ)*(p.factorial : ℤ)^4*t := by
    linear_combination ((2*p).factorial : ℤ)*D*h+2*(p:ℤ)*eq
  rw [centralFactor] at hh
  have ne : (p.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  apply mul_left_cancel₀ (pow_ne_zero 4 ne)
  linear_combination hh

theorem halve (m a b : ℤ) (odd : Odd m) (h : 2*a ≡ 2*b [ZMOD m]) : a ≡ b [ZMOD m] := by
  obtain ⟨r,hr⟩ := odd
  obtain ⟨k,hk⟩ := h.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨b-a-r*k,?_⟩
  linear_combination (a-b)*hr-r*hk

theorem reducedDigit (p : ℕ) (pos : 0 < p) (odd : Odd p) (D w t : ℤ)
    (eq : ((2*p).factorial : ℤ) * ((2*p-1).factorial : ℤ) * D = (p.factorial : ℤ)^4*t)
    (bin : ((2*p).choose p : ℤ) = 2+(p:ℤ)^3*w)
    (ht : t ≡ -5*(p:ℤ)^2*w [ZMOD (p:ℤ)^3]) :
    2*D ≡ -5*(p:ℤ)^3*w [ZMOD (p:ℤ)^4] := by
  have o : Odd (p:ℤ) := by exact_mod_cast odd
  have h := reduceEquality p pos D t eq
  rw [bin] at h
  obtain ⟨u,hu⟩ := ht.dvd
  have h1 : 2*D ≡ 0 [ZMOD (p:ℤ)] := by
    apply halve _ _ _ o
    rw [Int.modEq_iff_dvd]
    refine ⟨((p:ℤ)^5*w^2+4*(p:ℤ)^2*w)*D-2*t,?_⟩
    linear_combination -h
  obtain ⟨a,ha⟩ := (halve _ D 0 o (by simpa using h1)).dvd
  apply halve _ _ _ o.pow
  rw [Int.modEq_iff_dvd]
  refine ⟨2*u-((p:ℤ)^3*w^2+4*w)*a,?_⟩
  linear_combination -h+2*(p:ℤ)*hu-((p:ℤ)^6*w^2+4*(p:ℤ)^3*w)*ha

end GraphMatroidFrontier
