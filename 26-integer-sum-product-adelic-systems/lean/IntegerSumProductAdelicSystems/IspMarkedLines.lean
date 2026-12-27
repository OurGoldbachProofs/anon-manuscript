import IntegerSumProductAdelicSystems.IspModernInterfaces
import IntegerSumProductAdelicSystems.IspRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def ReducedFamily (S : Finset ℚ) (D : ℕ) (x y : ℚ → ℕ) : Prop :=
  ∀ u ∈ S, 0 < x u ∧ 0 < y u ∧ Nat.Coprime (x u) (y u) ∧
    (x u : ℚ) / y u = u ∧ Supported D (x u * y u)

def contact (D : ℕ) (x y : ℚ → ℕ) (u : ℚ) := Nat.gcd (Nat.dist (x u) (y u)) D

def height (x y : ℚ → ℕ) (u : ℚ) := max (x u) (y u)

def excess (k D : ℕ) (x y : ℚ → ℕ) (u : ℚ) : Prop :=
  rad D * height x y u < contact D x y u ^ k

theorem marked_lines_grid {k D : ℕ} {P : MvPolynomial (Fin k) ℚ}
    (hk : 2 ≤ k) (hD : 0 < D) (hv : TruncatedMarkedLines k P)
    {S : Finset ℚ} {x y : ℚ → ℕ} (hs : ReducedFamily S D x y)
    (hne : ∀ u ∈ S, u ≠ 1) (hb : ∀ u ∈ S, excess k D x y u) :
    S.card ≤ P.totalDegree := by
  apply grid_bound hv.1
  intro u hu
  by_contra h
  have hh := fun i => hs (u i) (hu i)
  have hxy : ∀ i, x (u i) ≠ y (u i) := by
    intro i he
    have ey : (y (u i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hh i).2.1.ne'
    exact hne _ (hu i) ((hh i).2.2.2.1.symm.trans (by rw [he, div_self ey]))
  have hp : 0 < k := by omega
  have hv' := hv.2 (x ∘ u) (y ∘ u)
    (fun i => ⟨(hh i).1,(hh i).2.1,hxy i,(hh i).2.2.1⟩) (by
      have he : (fun i => ((x ∘ u) i : ℚ) / (y ∘ u) i) = u :=
        funext fun i => (hh i).2.2.2.1
      rwa [he])
  have hr := strip_radical hD (x ∘ u) (y ∘ u) (fun i => (hh i).2.2.2.2) hxy
  have he := strict_prod hp (fun i => rad D * height x y (u i))
    (fun i => contact D x y (u i) ^ k) (fun i => hb _ (hu i))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow] at he
  exact joint_contradiction hp (Finset.prod_pos fun i _ =>
    lt_of_lt_of_le (hh i).1 (le_max_left _ _)) hv' hr he

theorem exceptional_ratios {k D : ℕ} {P : MvPolynomial (Fin k) ℚ}
    (hk : 2 ≤ k) (hD : 0 < D) (hv : TruncatedMarkedLines k P)
    {S : Finset ℚ} {x y : ℚ → ℕ} (hs : ReducedFamily S D x y)
    (E : Finset ℚ) (he : E ⊆ S) (hb : ∀ u ∈ E, excess k D x y u) :
    E.card ≤ P.totalDegree + 1 := by
  have h := marked_lines_grid hk hD hv (S := E.erase 1) (x := x) (y := y)
    (fun u hu => hs u (he (Finset.mem_of_mem_erase hu)))
    (fun _ hu => (Finset.mem_erase.mp hu).1)
    (fun u hu => hb u (Finset.mem_of_mem_erase hu))
  by_cases h₁ : (1 : ℚ) ∈ E
  · rw [Finset.card_erase_of_mem h₁] at h
    omega
  rw [Finset.erase_eq_of_notMem h₁] at h
  omega

theorem contact_log_le {k D : ℕ} (hD : 0 < D) {x y : ℚ → ℕ} (u : ℚ)
    (hu : ¬excess k D x y u) (hx : 0 < x u) :
    (k : ℝ) * Real.log (contact D x y u) ≤ Real.log (rad D) + Real.log (height x y u) := by
  have hg : 0 < contact D x y u := Nat.gcd_pos_of_pos_right _ hD
  have hh : 0 < height x y u := lt_of_lt_of_le hx (le_max_left _ _)
  have hn : contact D x y u ^ k ≤ rad D * height x y u := le_of_not_gt hu
  have he := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pow_pos hg))
    (Nat.cast_le.mpr hn)
  rwa [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.mpr (rad_pos _).ne') (Nat.cast_ne_zero.mpr hh.ne')] at he

theorem weighted_contact {k D : ℕ} {P : MvPolynomial (Fin k) ℚ}
    (hk : 2 ≤ k) (hD : 0 < D) (hv : TruncatedMarkedLines k P)
    {S : Finset ℚ} {x y : ℚ → ℕ} (hs : ReducedFamily S D x y)
    (w : ℚ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hw : ∀ u ∈ S, 0 ≤ w u ∧ w u ≤ b) :
    (k : ℝ) * (∑ u ∈ S, w u * Real.log (contact D x y u)) ≤
      (∑ u ∈ S, w u) * Real.log (rad D) + (∑ u ∈ S, w u * Real.log (height x y u)) +
      (P.totalDegree + 1 : ℝ) * (b * (k * Real.log D)) := by
  classical
  let c := b * (k * Real.log D)
  have hc : 0 ≤ c := mul_nonneg hb (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  let E := S.filter (excess k D x y)
  have hE := exceptional_ratios hk hD hv hs E (Finset.filter_subset _ _)
    (fun _ hu => (Finset.mem_filter.mp hu).2)
  have hcount : (∑ u ∈ S, if excess k D x y u then c else 0) ≤ (P.totalDegree + 1 : ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE) hc
  refine le_trans ?_ (add_le_add_right hcount _)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  rw [← mul_assoc, mul_comm (k : ℝ), mul_assoc, ← mul_add]
  split
  · have hg : 0 < contact D x y u := Nat.gcd_pos_of_pos_right _ hD
    have hlog : Real.log (contact D x y u) ≤ Real.log D :=
      Real.log_le_log (Nat.cast_pos.mpr hg) (Nat.cast_le.mpr (Nat.le_of_dvd hD (Nat.gcd_dvd_right _ _)))
    apply le_add_of_nonneg_of_le (mul_nonneg (hw _ hu).1
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
    exact mul_le_mul (hw _ hu).2 (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hb
  · rename_i h
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (contact_log_le hD u h (hs u hu).1) (hw _ hu).1

theorem abc_support_ceiling {q K D a b : ℕ} (abc : EffectiveAbc q K) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : Supported D (a*b*(a+b))) :
    (a+b) ^ q ≤ K * rad D ^ (q+1) := by
  have h := rad_dvd_of_support (rad_pos D) (n := a*b*(a+b))
    (fun p hp h => support_rad hD hp (hs p hp h))
  exact (abc.2 a b ha hb hab).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_of_dvd (rad_pos D) h) _))

end IntegerSumProductAdelicSystems
