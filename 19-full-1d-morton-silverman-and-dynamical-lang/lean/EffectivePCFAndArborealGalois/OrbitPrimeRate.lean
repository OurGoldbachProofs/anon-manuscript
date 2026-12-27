import Mathlib
import EffectivePCFAndArborealGalois.DepthChoice
import EffectivePCFAndArborealGalois.FixedLeaves

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.OrbitPrimeRate

export EffectivePCFAndArborealGalois.BinaryPortraits (W move move_one move_mul)
export EffectivePCFAndArborealGalois.FixedLeaves (x exact_proportion bounds)
export EffectivePCFAndArborealGalois.DepthChoice (depth window degree_bound integral_lower error_bound cube_bound)
export EffectivePCFAndArborealGalois.ArborealInterfaces (DedekindERH Chebotarev chebError logarithmicIntegral)

def event {n : ℕ} (H : Subgroup (W n)) : Set H := {w | ∃ v, move n w.val v = v}

theorem invariant {n : ℕ} (H : Subgroup (W n)) (g h : H) (hg : g ∈ event H) :
    h*g*h⁻¹ ∈ event H := by
  obtain ⟨v,hv⟩ := hg
  refine ⟨move n h.val v, ?_⟩
  change move n (h.val*g.val*h.val⁻¹) _ = _
  rw [← move_mul, inv_mul_cancel_right, move_mul, hv]

noncomputable def proportion {n : ℕ} (H : Subgroup (W n)) :=
  (Nat.card (event H) : ℝ) / Nat.card H

theorem subgroup_bound {n : ℕ} (H : Subgroup (W n)) :
    proportion H ≤ H.index * x n := by
  have ht : Nat.card (event H) ≤ Nat.card {w : W n // ∃ v, move n w v = v} :=
    Nat.card_le_card_of_injective (fun w => ⟨w.val.val, w.property⟩)
      (by
        intro a b e
        exact Subtype.ext (Subtype.ext (show a.val.val = b.val.val from
          (Subtype.mk.inj e))))
  have hz : (0:ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hi : (0:ℝ) < H.index := by exact_mod_cast (Subgroup.index_pos (H := H))
  rw [proportion, exact_proportion, ← H.index_mul_card, Nat.cast_mul]
  field_simp
  exact_mod_cast ht

noncomputable def countPrimes (X : ℝ) : ℕ := Nat.primeCounting ⌊X⌋₊

noncomputable def orbitCount (f : ℤ → ℤ) (z : ℤ) (X : ℝ) : ℕ := by
  classical
  exact ((Finset.range (⌊X⌋₊ + 1)).filter fun p : ℕ =>
    p.Prime ∧ ∃ i : ℕ, f^[i] z ≠ 0 ∧ (p:ℤ) ∣ f^[i] z).card

def RationalCount : Prop := ∀ X : ℝ, 2 ≤ X →
  |(countPrimes X : ℝ) - logarithmicIntegral X| ≤ chebError X 0 1

theorem prime_scale {t : ℝ} (ht : 256 ≤ t) (base : RationalCount) :
    Real.exp t / (4*t) ≤ countPrimes (Real.exp t) ∧
    3*Real.exp t / t^2 ≤ countPrimes (Real.exp t) ∧
    logarithmicIntegral (Real.exp t) ≤ 2*(countPrimes (Real.exp t) : ℝ) := by
  have hp : 0 < t := by linarith
  have he := base (Real.exp t) (by linarith [Real.add_one_le_exp t])
  have hb := error_bound ht (d := 1) (D := 0) (C := 1) (by norm_num)
    (by linarith [Real.add_one_le_exp (t/8)]) le_rfl (by positivity)
  have hu : 3*Real.exp t / t^2 ≤ Real.exp t / (4*t) := by
    field_simp
    linarith
  have hh : Real.exp t / (2*t) = 2*(Real.exp t / (4*t)) := by ring
  have hv := (abs_le.mp he).1
  have hw : Real.exp t / (4*t) ≤ countPrimes (Real.exp t) := by
    linarith [integral_lower ht]
  exact ⟨hw, hu.trans hw, by linarith⟩

/-- The reduction from unramified orbit primes at a fixed depth. As usual, the
exception count includes ramified primes, bad reduction and the short prefix. -/
structure TowerSlice (f : ℤ → ℤ) (z : ℤ) (n : ℕ) (C : ℝ) (I : ℕ) where
  H : Subgroup (W n)
  bound : H.index ≤ I
  logDisc : ℝ
  discriminant : logDisc ≤ C * 2^n * Nat.card H
  count : Set H → ℝ → ℕ
  estimate : Chebotarev logDisc count
  reduction : ∀ X : ℝ, 2 ≤ X →
    (orbitCount f z X : ℝ) ≤ count (event H) X + C * 2^n

theorem rate (erh : DedekindERH) (base : RationalCount) {t C : ℝ}
    {I : ℕ} {f : ℤ → ℤ} {z : ℤ} (hC : 1 ≤ C) (ht : 256 ≤ t)
    (S : TowerSlice f z (depth t) C I) :
    (orbitCount f z (Real.exp t) : ℝ) / countPrimes (Real.exp t) ≤
      (4*C + 4*I*(2+C)) / Real.log t := by
  let P : ℝ := countPrimes (Real.exp t)
  have hp : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hX : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  obtain ⟨hp1,hp2,hp3⟩ := prime_scale ht base
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp1
  have hw := window ht
  have hn : (2:ℝ)^(depth t) ≤ t := by linarith [hw.1]
  have hE : chebError (Real.exp t) S.logDisc (Nat.card S.H) ≤ C * P := by
    have hd : S.logDisc ≤ C*t*Nat.card S.H := S.discriminant.trans (by gcongr)
    apply (error_bound ht (by positivity) (degree_bound ht S.H) hC hd).trans
    unfold P
    convert mul_le_mul_of_nonneg_left hp2 hc.le using 1
    ring
  have ha : 0 ≤ proportion S.H := by unfold proportion; positivity
  have ht1 : (S.count (event S.H) (Real.exp t) : ℝ) ≤ proportion S.H * ((2+C)*P) := by
    have hz := (abs_le.mp (S.estimate.estimate erh _ (invariant S.H) _ hX)).2
    have hab : logarithmicIntegral (Real.exp t) + chebError (Real.exp t)
        S.logDisc (Nat.card S.H) ≤ (2+C)*P := by
      unfold P at *
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hab ha)
    unfold proportion
    linarith
  have ht2 : proportion S.H * Real.log t ≤ 4*I := by
    have hq : (S.H.index:ℝ) ≤ I := by exact_mod_cast S.bound
    have he := (subgroup_bound S.H).trans (mul_le_mul hq (bounds (depth t)).2
      (FixedLeaves.unit_interval _).1.le (by positivity))
    have hb : 2 / ((depth t:ℝ)+2) * Real.log t ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [hw.2]
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) I),
      mul_le_mul_of_nonneg_right he hL.le]
  have ht3 : C*2^(depth t)*Real.log t ≤ 4*C*P := by
    have he : t^3 ≤ Real.exp t :=
      le_trans (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ Real.exp (5*t/8) by linarith [Real.add_one_le_exp (5*t/8)])) (cube_bound ht)
    have hut : t^2 ≤ 4*P := by
      rw [div_le_iff₀ (by positivity)] at hp1
      apply le_of_mul_le_mul_right _ hp
      unfold P
      nlinarith
    have ht4 : 2^(depth t) * Real.log t ≤ t*t :=
      mul_le_mul hn (by linarith [Real.log_le_sub_one_of_pos hp]) hL.le hp.le
    nlinarith [mul_le_mul_of_nonneg_left (ht4.trans (by linarith : t*t ≤ 4*P)) hc.le]
  rw [div_le_div_iff₀ hP hL]
  have hi := (S.reduction (Real.exp t) hX).trans (add_le_add_left ht1 _)
  nlinarith [mul_le_mul_of_nonneg_right hi hL.le,
    mul_le_mul_of_nonneg_right ht2 (show 0 ≤ (2+C)*P by positivity)]

end EffectivePCFAndArborealGalois.OrbitPrimeRate

#print axioms EffectivePCFAndArborealGalois.OrbitPrimeRate.invariant
#print axioms EffectivePCFAndArborealGalois.OrbitPrimeRate.subgroup_bound
#print axioms EffectivePCFAndArborealGalois.OrbitPrimeRate.prime_scale
#print axioms EffectivePCFAndArborealGalois.OrbitPrimeRate.rate
