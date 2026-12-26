import TwistCompatibility.Elliptic.Dyadic.Calculation
import TwistCompatibility.Elliptic.Roots

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic
open Boundary (Codes candidates)
open Normalized (tail tail_valid)

/-- Separate an arbitrary valuation from the odd unit, with no precision cap. -/
def digit (v : Nat) (a : ℤ) := 4*(v%2) + (a%8).toNat/2

def exactCode (x : ℤ) :=
  let n := padicValInt 2 x
  digit n (x/2^n)

theorem exact_power (v : Nat) {a : ℤ} (ha : Odd a) :
    exactCode (2^v*a) = digit v a := by
  have hodd := Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp ha)
  have hn : a ≠ 0 := by intro h; exact hodd (h ▸ dvd_zero _)
  have hp : padicValInt 2 ((2:ℤ)^v) = v := by
    induction v with
    | zero => rw [pow_zero,padicValInt.eq_zero_of_not_dvd (by decide)]
    | succ v ih =>
      rw [pow_succ,padicValInt.mul (by positivity) (by decide),ih]
      exact congrArg (v + ·) (padicValInt.self (by decide : 1 < 2))
  simp only [exactCode,padicValInt.mul (by positivity : (2:ℤ)^v ≠ 0) hn,hp,
    padicValInt.eq_zero_of_not_dvd hodd,Nat.add_zero]
  rw [Int.mul_ediv_cancel_left a (by positivity : (2:ℤ)^v ≠ 0)]

theorem exact_difference {i j : Nat} {a b : ℤ} (ha : Odd a) (hb : Odd b) (hne : i ≠ j) :
    exactCode (2^i*a - 2^j*b) =
      digit (min i j) (2^(i-min i j)*a - 2^(j-min i j)*b) := by
  have he : 2^i*a - 2^j*b = 2^min i j * (2^(i-min i j)*a - 2^(j-min i j)*b) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,← pow_add,← pow_add,
      Nat.add_sub_of_le (Nat.min_le_left _ _), Nat.add_sub_of_le (Nat.min_le_right _ _)]
  rw [he]
  apply exact_power
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,Nat.sub_self,pow_zero,one_mul]
    exact ha.sub_even ((even_two.pow_of_ne_zero (by omega : j-i ≠ 0)).mul_right _)
  · rw [min_eq_right h.le,Nat.sub_self,pow_zero,one_mul]
    exact ((even_two.pow_of_ne_zero (by omega : i-j ≠ 0)).mul_right _).sub_odd hb

def trialVal (x : Nat) := (x.gcd 32).log2
def trialUnit (x : Nat) : ℤ := x / (2:ℤ)^trialVal x

/-- At every ordinary trial the three factors are nonzero. The two
differences use unequal valuations, including the even tail trial 32. -/
theorem trial_factors {v t x : Nat} (hv : v < 2) (ht : 0 < t)
    (hx : x ∈ candidates v (tail t)) :
    (x:ℤ) = 2^trialVal x * trialUnit x ∧ Odd (trialUnit x) ∧ trialVal x ≤ 5 ∧
      trialVal x ≠ v+2 ∧ trialVal x < v+t+2 := by
  have hh : ∀ a : Fin 2, ∀ b : Fin 7, ∀ z ∈ candidates a.val (b.val+1),
      (z:ℤ) = 2^trialVal z * trialUnit z ∧ trialUnit z % 2 = 1 ∧ trialVal z ≤ 5 ∧
      trialVal z ≠ a.val+2 ∧ trialVal z < a.val+(b.val+1)+2 := by decide +kernel
  have h := tail_valid t ht
  have hc := hh ⟨v,hv⟩ ⟨tail t-1,by omega⟩
  simp only [Nat.sub_add_cancel h.1] at hc
  obtain ⟨he,ho,hs,hn,hlt⟩ := hc x hx
  refine ⟨he,Int.odd_iff.mpr ho,hs,hn,?_⟩
  unfold tail at hlt
  split at hlt <;> omega

def putTrial (a b c : Nat) := if a ^^^ b ^^^ c == 0 then some (a+8*b) else none

def scaledTrial (v t : Nat) (u d : ℤ) (x : Nat) : Option Nat :=
  let e := trialVal x
  let a := trialUnit x
  let m := min e (v+2)
  putTrial (digit e a) (digit e (a-2^(v+t+2-e)*(u*d)))
    (digit m (2^(e-m)*a-2^(v+2-m)*d))

def scaledTorsion (v t : Nat) (u d : ℤ) : Codes :=
  [digit (v+t+v) (u*d*d) + 8*digit (v+t) (-(u*d)),
   digit (v+t) (u*d) + 8*digit (v+t+v) (u*d*(2^t*(u*d)-d))]

def unboundedGenerators (v t : Nat) (u d : ℤ) : Codes :=
  let h := 2^(v+t)*(u*d)
  let k := 2^v*d
  [exactCode (h*k)+8*exactCode (-h),exactCode h+8*exactCode (h*(h-k))] ++
    (candidates v (tail t)).filterMap (fun (x : Nat) =>
      putTrial (exactCode x) (exactCode (x-4*h)) (exactCode (x-4*k)))

theorem trial_eq {v t x : Nat} {u d : ℤ} (hv : v < 2) (ht : 0 < t) (hu : Odd u)
    (hd : Odd d) (hx : x ∈ candidates v (tail t)) :
    putTrial (exactCode x) (exactCode (x-4*(2^(v+t)*(u*d)))) (exactCode (x-4*(2^v*d))) =
      scaledTrial v t u d x := by
  obtain ⟨he,ho,_,hn,hl⟩ := trial_factors hv ht hx
  rw [he,show 4*(2^(v+t)*(u*d)) = 2^(v+t+2)*(u*d) by ring,
    show 4*(2^v*d) = 2^(v+2)*d by ring,
    exact_power _ ho,exact_difference ho (hu.mul hd) hl.ne,exact_difference ho hd hn,
    min_eq_left hl.le,Nat.sub_self,pow_zero,one_mul]
  rfl

theorem torsion_eq {v t : Nat} {u d : ℤ} (ht : 0 < t) (hu : Odd u) (hd : Odd d) :
    let h := 2^(v+t)*(u*d)
    let k := 2^v*d
    [exactCode (h*k)+8*exactCode (-h),exactCode h+8*exactCode (h*(h-k))] =
      scaledTorsion v t u d := by
  have ho := hu.mul hd
  have hdiff : Odd (2^t*(u*d)-d) :=
    ((even_two.pow_of_ne_zero ht.ne').mul_right _).sub_odd hd
  dsimp only
  rw [show 2^(v+t)*(u*d)*(2^v*d) = 2^(v+t+v)*(u*d*d) by ring,
    show -(2^(v+t)*(u*d)) = 2^(v+t)*(-(u*d)) by ring,
    show 2^(v+t)*(u*d)*(2^(v+t)*(u*d)-2^v*d) = 2^(v+t+v)*(u*d*(2^t*(u*d)-d)) by ring,
    exact_power _ (ho.mul hd),exact_power _ ho.neg,exact_power _ ho,
    exact_power _ (ho.mul hdiff)]
  rfl

theorem scale_eq {v t : Nat} {u d : ℤ} (hv : v < 2) (ht : 0 < t) (hu : Odd u) (hd : Odd d) :
    unboundedGenerators v t u d =
      scaledTorsion v t u d ++ (candidates v (tail t)).filterMap (scaledTrial v t u d) := by
  unfold unboundedGenerators
  exact congrArg₂ List.append (torsion_eq ht hu hd)
    (List.filterMap_congr fun _ hx => trial_eq hv ht hu hd hx)

end TwistCompatibility.Elliptic.Dyadic
