import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GSpSurface

open Finset

theorem fiberBound {A B : Type} [DecidableEq B] (S : Finset A) (T : Finset B)
    (f : A → B) (hf : ∀ a ∈ S, f a ∈ T)
    (h : ∀ b ∈ T, (S.filter (fun x => f x = b)).card ≤ 2) :
    S.card ≤ 2 * T.card := by
  calc
    S.card = ∑ b ∈ T, (S.filter (fun x => f x = b)).card :=
      (Finset.card_eq_sum_card_fiberwise hf)
    _ ≤ ∑ _b ∈ T, 2 := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

-- A quadratic with constant term one on each scaling orbit.
theorem scaleRoots {K : Type} [Field K] [DecidableEq K] (a b : K) (T : Finset K) :
    (T.filter (fun t => a*t^2+b*t+1=0)).card ≤ 2 := by
  let f : Polynomial K := Polynomial.C a * Polynomial.X^2 +
    Polynomial.C b * Polynomial.X + 1
  have hf : f ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval (0 : K)) h
    simp [f] at h0
  have hs : T.filter (fun t => a*t^2+b*t+1=0) ⊆ f.roots.toFinset := by
    intro x hx
    have he := (mem_filter.mp hx).2
    simpa [Polynomial.mem_roots hf, f] using he
  apply (Finset.card_le_card hs).trans
  apply (Multiset.toFinset_card_le _).trans
  apply (Polynomial.card_roots' f).trans
  unfold f
  compute_degree!

theorem torus {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (a b : Kˣ × Kˣ → K) :
    (∑ v : Kˣ × Kˣ, ((univ : Finset K).filter
      (fun t => a v*t^2+b v*t+1=0)).card) ≤ 2*(Fintype.card K - 1)^2 := by
  calc
    _ ≤ ∑ _v : Kˣ × Kˣ, 2 := sum_le_sum fun v _ => scaleRoots (a v) (b v) _
    _ = _ := by simp [Fintype.card_units, sq, Nat.mul_comm]

theorem klingen {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    ((univ : Finset K).filter (fun x => x*(1-x) ≠ 0)).card = Fintype.card K - 2 := by
  have h : (univ : Finset K).filter (fun x => x*(1-x) ≠ 0) =
      univ \ ({0,1} : Finset K) := by
    ext x
    simp [sub_eq_zero]
    tauto
  rw [h,card_sdiff_of_subset (subset_univ _)]
  simp

theorem cauchy {ι : Type} (T : Finset ι) (u : ι → ℝ) (m : ℝ)
    (parseval : (T.card:ℝ) * ∑ i ∈ T, u i ^ 2 = m) :
    (∑ i ∈ T, |u i|)^2 ≤ m := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => |u i|)
  simpa [← parseval] using h

theorem branch {R : Type} [CommRing R] (u v p j : R)
    (h : 1-(u+v)+(u*v+2*p)=j*p) :
    (u-1)*(v-1)=(j-2)*p := by linear_combination h

theorem fees :
    (1:ℚ)/2+5/12=11/12 ∧ (1:ℚ)/2+(7/2)/9=8/9 ∧
    (1:ℚ)/2+4/8=1 ∧ (4-1+2 : ℚ)=5 ∧ (8-3+1:ℚ)=6 ∧ (12-6:ℚ)=6 := by norm_num

theorem higher (g : ℚ) (hg : 3 ≤ g) :
    1/2 + (g^2+g/2)/(2*g^2+g+2) = 1 - 1/(2*g^2+g+2) := by
  have : 0 < 2*g^2+g+2 := by nlinarith
  field_simp
  ring

theorem collision (r : ℚ) (hr : 0 < r) :
    (2-(r+8)/(9*r+4))*(1/2+2/r) = 1-(r-60)/(18*r+8) ∧
    1/2+4*((r+8)/(9*r+4)) = 1-(r-60)/(18*r+8) := by
  constructor <;> field_simp <;> ring

theorem threshold (r : ℚ) (hr : 0 < r) :
    (8/(r+4) < 1/8 ↔ 60 < r) := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem singlePrime :
    (1:ℚ)/2 + 4*(37/298) = 1-1/298 ∧
    (2-2*(37/298))*((1:ℚ)/2+2/29) = 1-1/298 ∧
    (2-(8/33))*((1:ℚ)/2+2/29) = 1 := by norm_num

end GSpSurface

#print axioms GSpSurface.fiberBound
#print axioms GSpSurface.scaleRoots
#print axioms GSpSurface.torus
#print axioms GSpSurface.klingen
#print axioms GSpSurface.cauchy
#print axioms GSpSurface.branch
#print axioms GSpSurface.fees
#print axioms GSpSurface.higher
#print axioms GSpSurface.collision
#print axioms GSpSurface.threshold
#print axioms GSpSurface.singlePrime
