import EffectiveZeroSpacingAndShortPrimes.ZeroSpacingInterfaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

def sharpKnots : List ℤ :=
  [748811,746447,739342,727459,710750,689159,662624,631063,594365,552417,505175,
   452804,395875,335543,273665,212744,155674,105308,63931,32801,11904,0,-5027,-5646,
   -4135,-2181,-715,0,132,0,-139,-175,-122,-47,0,10,0,-9,-9,-4,0,1,0,-1]

def finiteKnots : List ℤ :=
  [757134,754551,746794,733829,715606,692072,663213,629073,589733,545243,495574,
   440686,380793,316792,250695,185759,126109,75842,37881,13080,0,-4514,-4214,
   -2293,-683,0,0,-192,-264,-182,-63,0,0,-18,-20,-9,0,0,-3,-3,-1]

def doubledMass (b : List ℤ) : ℤ := 2*b.sum - b.headD 0

def tailCharge (b : List ℤ) : ℤ := doubledMass ((b.drop 16).map fun x => max x 0)

def curvature (b : List ℤ) : ℤ :=
  20 * ((b.zipIdx.map fun p => |p.1| * (p.2 : ℤ)^2).sum)

theorem sharp_data :
    doubledMass sharpKnots = 17910777 ∧ tailCharge sharpKnots = 583848 ∧
    curvature sharpKnots = 12296198860 := by decide +kernel

theorem finite_data :
    doubledMass finiteKnots = 17518866 ∧ tailCharge finiteKnots = 379715 ∧
    curvature finiteKnots = 11106902680 := by decide +kernel

theorem tail_linear (u a b : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    max ((1-u)*a + u*b) 0 ≤ (1-u)*max a 0 + u*max b 0 := by
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hv))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hv) (le_max_right _ _))
      (mul_nonneg hu (le_max_right _ _))

theorem sharp_ratio (U : ℝ)
    (h : U ≤ 835296 + (curvature sharpKnots : ℝ) / (8 * 4096^2)) :
    16 * U < 8354 / 10000 *
      ((doubledMass sharpKnots : ℝ) - 36 / 11 * (tailCharge sharpKnots : ℝ)) := by
  rw [sharp_data.2.2] at h
  rw [sharp_data.1, sharp_data.2.1]
  norm_num at h ⊢
  linarith

theorem finite_ratio (U : ℝ)
    (h : U ≤ 852811 + (curvature finiteKnots : ℝ) / (8 * 4096^2)) :
    16 * U < 853 / 1000 *
      ((doubledMass finiteKnots : ℝ) - 4 * (tailCharge finiteKnots : ℝ)) := by
  rw [finite_data.2.2] at h
  rw [finite_data.1, finite_data.2.1]
  norm_num at h ⊢
  linarith

theorem gap_witness (w : ℕ → ℝ) (n : ℕ) (main zeros trivial tail powers : ℝ)
    (test : ℕ → Prop) (eq : IntervalFormula w n main zeros trivial)
    (hout : (∀ k ∈ Finset.range n, ¬ test k) →
      (∑ k ∈ Finset.range n, w k) ≤ tail + powers)
    (gain : zeros + trivial + tail + powers < main) :
    ∃ k ∈ Finset.range n, test k := by
  by_contra! h
  unfold IntervalFormula at eq
  linarith [hout h]

theorem effective_margin (main zeros trivial tail powers U : ℝ)
    (hm : 854 / 1000 * (doubledMass finiteKnots : ℝ) - 1000 ≤ main)
    (hz : zeros ≤ 16*U + 2000)
    (hu : U ≤ 852811 + (curvature finiteKnots : ℝ) / (8 * 4096^2))
    (ht : tail ≤ 854 / 1000 * (4005 / 1000) * (tailCharge finiteKnots : ℝ) + 1000)
    (hp : powers ≤ 2000) (hr : trivial ≤ 1000) :
    zeros + trivial + tail + powers < main := by
  rw [finite_data.1] at hm
  rw [finite_data.2.2] at hu
  rw [finite_data.2.1] at ht
  norm_num at hm hu ht
  linarith

theorem sharp_margin (main zeros trivial tail powers U : ℝ)
    (hm : 839 / 1000 * (doubledMass sharpKnots : ℝ) - 1000 ≤ main)
    (hz : zeros ≤ 16*U + 2000)
    (hu : U ≤ 835296 + (curvature sharpKnots : ℝ) / (8 * 4096^2))
    (ht : tail ≤ 839 / 1000 * (33 / 10) * (tailCharge sharpKnots : ℝ) + 1000)
    (hp : powers ≤ 2000) (hr : trivial ≤ 1000) :
    zeros + trivial + tail + powers < main := by
  rw [sharp_data.1] at hm
  rw [sharp_data.2.2] at hu
  rw [sharp_data.2.1] at ht
  norm_num at hm hu ht
  linarith

theorem next_prime (p q : ℕ) (hpq : p < q) (hq : q.Prime)
    (hmin : ∀ k : ℕ, k.Prime → p < k → q ≤ k) (B : ℝ)
    (h : ∃ k : ℕ, k.Prime ∧ p < k ∧ (k : ℝ) ≤ p + B) :
    0 < (q : ℝ) - p ∧ (q : ℝ) - p ≤ B ∧ 2 ≤ q := by
  obtain ⟨k, hk, hpk, hkb⟩ := h
  have eq : (q : ℝ) ≤ k := by exact_mod_cast hmin k hk hpk
  exact ⟨sub_pos.mpr (by exact_mod_cast hpq), by linarith, hq.two_le⟩

end EffectiveZeroSpacingAndShortPrimes
