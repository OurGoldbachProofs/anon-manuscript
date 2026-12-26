module

public import GRHSynthesisV2.RootPair
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
open Real Finset GRHCanon.RootSieve
open scoped Classical

variable {S T : Finset ℕ} {x y z : ℝ}

def fiber (N : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => n.primeFactors = T

/-- Removing one copy of a prime i maps its fiber into two disjoint
fibers, according as it still occurs or has disappeared. -/
theorem fiber_mass (hs : ∀ i ∈ T, Nat.Prime i) (N : ℕ) :
    (∑ n ∈ fiber N T, (n:ℝ)⁻¹) ≤ variance T := by
  induction T using Finset.induction_on with
  | empty =>
    have h : fiber N ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp h₂).resolve_left
        (Nat.ne_of_gt (mem_Icc.mp h₁).1))
    simpa only [sum_singleton,Nat.cast_one,inv_one,variance,prod_empty] using
      sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)⁻¹) h (fun _ _ _ => by positivity)
  | @insert i T hi ih =>
    let V := fiber N (insert i T)
    let W := fiber N T
    have hp := hs i (mem_insert_self _ _)
    have h₁ : (1:ℝ) < i := by exact_mod_cast hp.one_lt
    have hin (n : ℕ) (hn : n ∈ V) : n/i * i = n :=
      Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (by
        rw [(mem_filter.mp hn).2]; exact mem_insert_self _ _))
    have hmem : V.image (· / i) ⊆ V ∪ W := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨hu,he⟩ := mem_filter.mp hn
      have hn₀ := Nat.ne_of_gt (mem_Icc.mp hu).1
      have hm₀ : n/i ≠ 0 := fun h => hn₀ (by simpa [h] using (hin n hn).symm)
      have hm' : n/i ∈ Icc 1 N := mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hm₀,(Nat.div_le_self n i).trans (mem_Icc.mp hu).2⟩
      have hh : insert i (n/i).primeFactors = insert i T := by
        rw [← he]
        conv => rhs; rw [← hin n hn, Nat.primeFactors_mul hm₀ hp.ne_zero, hp.primeFactors]
        simp
      rcases em (i ∈ (n/i).primeFactors) with h|h
      · rw [insert_eq_of_mem h] at hh
        exact mem_union_left _ (mem_filter.mpr ⟨hm',hh⟩)
      · have he' := congrArg (fun U => erase U i) hh
        rw [erase_insert h,erase_insert hi] at he'
        exact mem_union_right _ (mem_filter.mpr ⟨hm',he'⟩)
    have hdis : Disjoint V W := by
      refine disjoint_left.mpr fun n hn hw => hi ?_
      rw [← (mem_filter.mp hw).2, (mem_filter.mp hn).2]
      exact mem_insert_self _ _
    have h : (i:ℝ) * ∑ n ∈ V, (n:ℝ)⁻¹ ≤
        (∑ n ∈ V, (n:ℝ)⁻¹) + variance T := by
      calc
        _ = ∑ n ∈ V.image (· / i), (n:ℝ)⁻¹ := by
          rw [sum_image (by
            intro n hn m hm he
            exact (hin n hn).symm.trans ((congrArg (· * i) he).trans (hin m hm))),mul_sum]
          refine sum_congr rfl fun n hn => ?_
          have h0 := hp.pos
          rw [show (n:ℝ) = (↑(n/i:ℕ) : ℝ) * i by exact_mod_cast (hin n hn).symm]
          rw [mul_inv, mul_left_comm,mul_inv_cancel₀ (by positivity : (i:ℝ) ≠ 0), mul_one]
        _ ≤ ∑ n ∈ V ∪ W, (n:ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ => by positivity
        _ ≤ _ := by
          rw [sum_union hdis]
          exact add_le_add le_rfl (ih fun j hj => hs j (mem_insert_of_mem hj))
    rw [variance, prod_insert hi, one_div_mul_eq_div, le_div_iff₀ (by linarith : (0:ℝ) < i-1)]
    change (∑ n ∈ V, (n:ℝ)⁻¹) * _ ≤ variance T
    linarith only [h]

/-- Harmonic mass through exp(y/2) fits under the tapered first moment. -/
theorem full_first (hs : ∀ i ∈ S, Nat.Prime i) (hy : 0 ≤ y) (hz : y ≤ z)
    (hu : primes (y/2) ⊆ S) :
    y^2/4 ≤ first S z := by
  let N := ⌊exp (y/2)⌋₊
  have h₀ := log_le_harmonic_floor (exp (y/2)) (exp_pos _).le
  rw [log_exp] at h₀
  have hmap (n : ℕ) (hn : n ∈ Icc 1 N) : n.primeFactors ∈ S.powerset := by
    refine mem_powerset.mpr fun i hi => hu ?_
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hi)).trans
        (mem_Icc.mp hn).2,Nat.prime_of_mem_primeFactors hi⟩
  have hsum : (harmonic N : ℝ) = ∑ T ∈ S.powerset, ∑ n ∈ fiber N T, (n:ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, fiber]
    exact (sum_fiberwise_of_maps_to hmap _).symm
  calc
    _ ≤ y/2 * (harmonic N : ℝ) := by
      rw [show y^2/4 = y/2*(y/2) by ring]
      exact mul_le_mul_of_nonneg_left h₀ (by positivity)
    _ ≤ _ := by
      rw [hsum, mul_sum,first]
      refine sum_le_sum fun T ht => ?_
      have hp : ∀ i ∈ T, Nat.Prime i := fun i hi => hs i (mem_powerset.mp ht hi)
      rcases (fiber N T).eq_empty_or_nonempty with h|⟨n,hn⟩
      · rw [h,sum_empty,mul_zero]
        exact mul_nonneg (cap_nonneg z T) (var_pos hs ht).le
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      have hcost : cost T ≤ y/2 := by
        rw [cost_eq hp,log_le_iff_le_exp (Nat.cast_pos.mpr (prod_pos fun i hi => (hp i hi).pos))]
        refine le_trans (Nat.cast_le.mpr ?_) (Nat.floor_le (exp_pos _).le)
        rw [← he]
        exact (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.prod_primeFactors_dvd n)).trans (mem_Icc.mp hn).2
      exact mul_le_mul (by unfold cap; linarith [le_max_left (z-cost T) 0]) (fiber_mass hp N)
        (sum_nonneg fun _ _ => by positivity) (cap_nonneg _ _)

end
end GRHSynthesisV2.RootSieve
