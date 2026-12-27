import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.CriticalValueHeight

/-- U is the weighted coefficient radius and V the critical-value radius.
The terms describe an evaluated homogeneous ideal identity at a place. -/
structure IdentityBound (d : ℕ) (U V B : ℝ) where
  exponent : ℕ
  large : d ≤ exponent
  terms : ℕ
  weight : Fin terms → ℝ
  level : Fin terms → ℕ
  positive : ∀ i, 0 ≤ weight i
  degree : ∀ i, 1 ≤ level i ∧ d * level i ≤ exponent
  budget : (∑ i, weight i) ≤ B
  evaluation : U^exponent ≤ ∑ i, weight i * U^(exponent - d*level i) * V^level i

theorem recover {d : ℕ} {U V B : ℝ} (hu : 1 ≤ U) (hv : 1 ≤ V) (hb : 1 ≤ B)
    (h : IdentityBound d U V B) : U^d ≤ B*V := by
  have hp : 0 < U := by linarith
  by_cases he : U^d ≤ V
  · exact he.trans (le_mul_of_one_le_left (by linarith) hb)
  have ha (i : Fin h.terms) :
      h.weight i * U^(h.exponent - d*h.level i) * V^h.level i ≤
        h.weight i * (U^(h.exponent - d) * V) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (h.degree i).1; omega :
      h.level i ≠ 0)
    have hdeg := (h.degree i).2
    rw [hk, Nat.mul_succ] at hdeg
    rw [hk, pow_succ V, ← mul_assoc, mul_assoc (h.weight i), mul_assoc (h.weight i)]
    apply mul_le_mul_of_nonneg_left _ (h.positive i)
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    calc
      _ ≤ U^(h.exponent - d*(k+1)) * (U^d)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_of_not_ge he) k)
          (by positivity)
      _ = _ := by
        rw [← pow_mul, ← pow_add, Nat.mul_succ]
        congr 1
        omega
  have hl := h.evaluation.trans (Finset.sum_le_sum (fun i _ => ha i))
  rw [← Finset.sum_mul] at hl
  apply le_of_mul_le_mul_right _ (pow_pos hp (h.exponent-d))
  rw [← pow_add, Nat.add_sub_of_le h.large]
  exact hl.trans (by
    rw [mul_right_comm B, mul_assoc]
    exact mul_le_mul_of_nonneg_right h.budget
      (mul_nonneg (by positivity) (by linarith)))

theorem finite_escape {X : Type*} (f : X → X) (z : X) (norm : X → ℝ)
    (R : ℝ) (escape : ∀ y, R < norm y → norm y < norm (f y))
    (pcf : (Set.range fun j : ℕ => f^[j] z).Finite) : norm (f z) ≤ R := by
  obtain ⟨y,hy,hmax⟩ := pcf.exists_maximalFor norm _ ⟨z, 0, rfl⟩
  have h : norm y ≤ R := by
    by_contra! h
    have hm : f y ∈ Set.range fun j : ℕ => f^[j] z := by
      obtain ⟨j,rfl⟩ := hy
      exact ⟨j+1, Function.iterate_succ_apply' _ _ _⟩
    exact (not_lt.mpr (hmax hm (escape y h).le)) (escape y h)
  have ht : f z ∈ Set.range fun j : ℕ => f^[j] z := ⟨1,rfl⟩
  exact (le_of_not_gt (fun he => (not_lt.mpr (hmax ht he.le)) he)).trans h

/-- A finite set of places containing the archimedean and all contributing places.
The local heights are logarithmic. G is the largest critical-value escape rate. -/
structure Places (ι : Type*) (d : ℕ) where
  weight : ι → ℝ
  nonneg : ∀ v, 0 ≤ weight v
  U : ι → ℝ
  V : ι → ℝ
  B : ι → ℝ
  M : ι → ℝ
  G : ι → ℝ
  radius : ι → ℝ
  u1 : ∀ v, 1 ≤ U v
  v1 : ∀ v, 1 ≤ V v
  b1 : ∀ v, 1 ≤ B v
  identities : ∀ v, U v = 1 ∨ Nonempty (IdentityBound d (U v) (V v) (B v))
  coefficients : ∀ v, M v ≤ (d:ℝ) * Real.log (U v)
  escape : ∀ v, Real.log (V v) ≤ G v + Real.log (U v) + radius v

variable {ι : Type*} {d : ℕ}

theorem local_bound (P : Places ι d) (hd : 2 ≤ d) (v : ι) :
    ((d:ℝ)-1) * P.M v ≤ d * (P.G v + P.radius v + Real.log (P.B v)) := by
  have hu := P.u1 v
  have hv := P.v1 v
  have hb := P.b1 v
  have hp : 0 < P.U v := by linarith
  have h : (P.U v)^d ≤ P.B v * P.V v := by
    rcases P.identities v with e | he
    · rw [e, one_pow]; exact one_le_mul_of_one_le_of_one_le hb hv
    · exact recover hu hv hb (Classical.choice he)
  have hl := Real.log_le_log (pow_pos hp d) h
  rw [Real.log_pow, Real.log_mul (by linarith) (by linarith)] at hl
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha : ((d:ℝ)-1) * Real.log (P.U v) ≤
      P.G v + P.radius v + Real.log (P.B v) := by linarith [P.escape v]
  nlinarith [mul_le_mul_of_nonneg_left (P.coefficients v) (show 0 ≤ (d:ℝ)-1 by linarith),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) d)]

variable [Fintype ι]

noncomputable def total (P : Places ι d) (f : ι → ℝ) := ∑ v, P.weight v * f v

theorem global_bound (P : Places ι d) (hd : 2 ≤ d) :
    total P P.M ≤ (d:ℝ) / (d-1 : ℝ) *
      (total P P.G + total P P.radius + total P (fun v => Real.log (P.B v))) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < (d:ℝ)-1)]
  unfold total
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  linarith [mul_le_mul_of_nonneg_left (local_bound P hd v) (P.nonneg v)]

theorem pcf_bound (P : Places ι d) (hd : 2 ≤ d) (pcf : ∀ v, P.G v = 0)
    (arch : total P P.radius ≤ Real.log (2*d)) :
    total P P.M ≤ (d:ℝ) / (d-1 : ℝ) *
      (Real.log (2*d) + total P (fun v => Real.log (P.B v))) := by
  apply (global_bound P hd).trans
  have hz : total P P.G = 0 := by simp [total, pcf]
  rw [hz, zero_add]
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_left (add_le_add_left arch _) (div_nonneg (by positivity)
    (by linarith))

end EffectivePCFAndArborealGalois.CriticalValueHeight

#print axioms EffectivePCFAndArborealGalois.CriticalValueHeight.recover
#print axioms EffectivePCFAndArborealGalois.CriticalValueHeight.finite_escape
#print axioms EffectivePCFAndArborealGalois.CriticalValueHeight.local_bound
#print axioms EffectivePCFAndArborealGalois.CriticalValueHeight.global_bound
#print axioms EffectivePCFAndArborealGalois.CriticalValueHeight.pcf_bound
