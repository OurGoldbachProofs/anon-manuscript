import GraphMatroidUltimateCore.FrequencyResidue

/-!
The univariate profiles obtained by restricting a quadratic function to
the affine lines of the plane. Coefficients and changes of labels are explicit.
-/

noncomputable section
namespace GraphMatroidUltimate

open Finset Equiv
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def frequencyParam (l : FrequencyLine p) (t : K) : K × K :=
  match l.1 with
  | none => (l.2, t)
  | some m => (t, l.2+m*t)

theorem frequencyI_weight {X : Type*} [Fintype X] (u : X) (g : X → ℤ) :
    ∑ y, g y * frequencyI (y = u) = g u := by
  rw [sum_eq_single_of_mem u (mem_univ _) (by
    intro y _ h
    simp [frequencyI, h])]
  simp [frequencyI]

theorem frequencyLine_hist (q : K × K → K) (l : FrequencyLine p) :
    frequencyHist q (frequencyOn l) =
      frequencyHist (fun t => q (frequencyParam l t)) (fun _ => True) := by
  funext u
  simp only [frequencyHist, frequencyI_and, show frequencyI True = 1 by simp [frequencyI],
    mul_one, Fintype.sum_prod_type]
  obtain ⟨s, c⟩ := l
  cases s with
  | none =>
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    exact frequencyI_weight c (fun x => frequencyI (q (x, y) = u))
  | some m =>
    refine sum_congr rfl fun x _ => ?_
    simp only [frequencyOn, frequencyCoord, sub_eq_iff_eq_add]
    exact frequencyI_weight (c+m*x) (fun y => frequencyI (q (x, y) = u))

def frequencyUnivariate (f : K → K) : ℤ :=
  frequencySum (frequencyHist f (fun _ => True))

theorem frequencyPrecompose (f : K → K) (e : Perm K) :
    frequencyUnivariate (fun i => f (e i)) = frequencyUnivariate f := by
  have h : frequencyHist (fun i => f (e i)) (fun _ => True) = frequencyHist f (fun _ => True) := by
    funext t
    exact Equiv.sum_comp e (fun i => frequencyI (f i = t ∧ True))
  rw [frequencyUnivariate, h, frequencyUnivariate]

theorem frequencyQuadratic (hp : 3 ≤ p) (a b c : K) (ha : a ≠ 0) :
    frequencyUnivariate (fun i => a*i^2+b*i+c) = frequencyUnivariate (fun i : K => i^2) := by
  have h2 : (2 : K) ≠ 0 := by
    have h : ((2 : ℕ) : K) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using h
  let t := b/(2*a)
  have ht : 2*a*t = b := mul_div_cancel₀ _ (mul_ne_zero h2 ha)
  have he : (fun i => a*i^2+b*i+c) = (fun i => a*(i+t)^2+(c-a*t^2)) := by
    funext i
    rw [← ht]
    ring
  rw [he]
  exact (frequencyLabel_affine (fun i => (i+t)^2) (fun _ => True) a (c-a*t^2) ha).trans
    (frequencyPrecompose (fun i => i^2) (Equiv.addRight t))

theorem frequencyLinear_profile (a b : K) (ha : a ≠ 0) :
    frequencyUnivariate (fun i => a*i+b) = (p.factorial : ℤ)^2 := by
  have e : frequencyUnivariate (fun i => a*i+b) = frequencyUnivariate (fun i : K => i) :=
    frequencyLabel_affine (fun i => i) (fun _ => True) a b ha
  have he (t : K) : frequencyHist (fun i => i) (fun _ => True) t = 1 := by
    simp only [frequencyHist, and_true]
    simpa only [one_mul] using frequencyI_weight t (fun _ => 1)
  rw [e, frequencyUnivariate, frequencySum]
  simp only [he, prod_const_one, sum_const, card_univ, frequencyPair_card, nsmul_eq_mul,
    Nat.cast_pow, mul_one]

theorem frequencyConstant_profile (b : K) :
    frequencyUnivariate (fun _ : K => b) = (p : ℤ)^p * frequencySum (frequencyDelta (p := p)) := by
  have e : frequencyUnivariate (fun _ : K => b) = frequencyUnivariate (fun _ : K => (0 : K)) := by
    simpa [frequencyUnivariate] using
      frequencyLabel_affine (fun _ : K => (0 : K)) (fun _ => True) 1 b one_ne_zero
  have he (t : K) : frequencyHist (fun _ : K => (0 : K)) (fun _ => True) t =
      p * frequencyDelta t := by
    simp only [frequencyHist, and_true, sum_const, card_univ, ZMod.card, nsmul_eq_mul, frequencyDelta]
  rw [e, frequencyUnivariate, frequencySum, frequencySum]
  simp only [he, prod_mul_distrib, prod_const, card_univ, ZMod.card, Finset.mul_sum]

end GraphMatroidUltimate
