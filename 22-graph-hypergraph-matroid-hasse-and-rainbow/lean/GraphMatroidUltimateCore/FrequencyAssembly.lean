import GraphMatroidUltimateCore.FrequencyPencil

/-!
Exact two-dimensional count after summing the linear part of the quadratic.
Only the unrestricted whole-plane profiles still depend on the linear part.
-/

noncomputable section
namespace GraphMatroidUltimate

open Finset

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def frequencyQ (A B C u v : K) (z : K × K) : K :=
  (A*z.1^2+2*B*z.1*z.2+C*z.2^2)/2 + u*z.1 + v*z.2

def frequencyIso (A B C : K) : ℤ :=
  frequencyI (C = 0) + ∑ t : K, frequencyI (A+2*B*t+C*t^2=0)

def frequencyIsoWeight (p : ℕ) [Fact p.Prime] : ℤ :=
  ((p : ℤ)-1)*(p.factorial : ℤ)^2 + (p : ℤ)^p * frequencySum (frequencyDelta (p := p))

theorem frequencyDirections_main (A B C : K) :
    ∑ s : Option K, frequencyDirectionMain (frequencyDirection A B C s) =
    frequencyIso A B C * frequencyIsoWeight p +
    (p+1-frequencyIso A B C) * (p * frequencyUnivariate (fun i : K => i^2)) := by
  have h (a : K) : frequencyDirectionMain a =
      frequencyI (a=0) * frequencyIsoWeight p +
      (1-frequencyI (a=0)) * (p * frequencyUnivariate (fun i : K => i^2)) := by
    by_cases e : a = 0 <;> simp [frequencyDirectionMain, frequencyI, frequencyIsoWeight, e]
  have he : ∑ s : Option K, frequencyI (frequencyDirection A B C s = 0) = frequencyIso A B C := by
    rw [Fintype.sum_option]
    rfl
  simp only [h, sum_add_distrib, ← sum_mul, sum_sub_distrib, he, sum_const, card_univ,
    Fintype.card_option, ZMod.card, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one]

theorem frequencyAllLines (hp : 3 ≤ p) (A B C : K) :
    ∑ u : K, ∑ v : K, ∑ l : FrequencyLine p,
      frequencySum (frequencyHist (frequencyQ A B C u v) (frequencyOn l)) =
    (p : ℤ)^2 * (frequencyIso A B C * frequencyIsoWeight p +
    (p+1-frequencyIso A B C) * (p * frequencyUnivariate (fun i : K => i^2))) := by
  let f := fun (u v : K) (l : FrequencyLine p) =>
    frequencySum (frequencyHist (frequencyQ A B C u v) (frequencyOn l))
  have hs (u : K) : (∑ v : K, ∑ l : FrequencyLine p, f u v l) =
      ∑ l : FrequencyLine p, ∑ v : K, f u v l := sum_comm
  change (∑ u, ∑ v, ∑ l, f u v l) = _
  simp_rw [hs]
  rw [sum_comm, Fintype.sum_prod_type, ← frequencyDirections_main, mul_sum]
  exact sum_congr rfl (fun s _ => frequencyDirection_sum hp A B C s)

theorem frequencyPlane_total (hp : 3 ≤ p) (A B C : K) :
    ∑ u : K, ∑ v : K, frequencyGoodCount (frequencyQ A B C u v) =
      (∑ u : K, ∑ v : K, frequencySum (frequencyHist (frequencyQ A B C u v) (fun _ => True))) -
      (p : ℤ)^2 * frequencyIso A B C * frequencyIsoWeight p -
      (p : ℤ)^3 * (p+1-frequencyIso A B C) * frequencyUnivariate (fun i : K => i^2) +
      (p : ℤ)^5 * frequencySum (frequencyDelta (p := p)) := by
  simp only [frequencyCorrection, sum_add_distrib, sum_sub_distrib, frequencySingleton,
    sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul,
    frequencyAllLines hp A B C]
  ring

end GraphMatroidUltimate
