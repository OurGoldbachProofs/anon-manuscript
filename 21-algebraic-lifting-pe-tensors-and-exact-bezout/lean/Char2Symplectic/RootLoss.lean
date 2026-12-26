import Char2Symplectic.Length

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Polynomial

variable {K : Type*} [Field K]

theorem crossResultant (p h t r : K) :
    p * (h + r*(h+1)) - h * (p + r*(p-t)) = r*(p+t*h) := by ring

/-- The observability numerator and the characteristic polynomial
cannot vanish at the same point for a transcendental feedback
parameter. The argument also handles a zero of the unperturbed p. -/
theorem noCommon {L : Type*} [Field L] (ι : K →+* L)
    (h : K) (r : L) (generic : ∀ a : K, r ≠ ι a)
    (lost : ι h + r * ι (h+1) = 0) : False := by
  have eq (a b : K) (e : ι a + r * ι b = 0) : a = 0 ∧ b = 0 := by
    by_cases hb : b = 0
    · simp [hb] at e
      exact ⟨e,hb⟩
    exfalso
    apply generic (-a/b)
    rw [map_div₀,map_neg,eq_div_iff (show ι b ≠ 0 by simpa using hb)]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
  obtain ⟨ha,hb⟩ := eq h (h+1) lost
  simp [ha] at hb

/-- Every off-axis zero of the mixed discriminant would force one
of two nonzero input columns into an injective numerator's kernel. -/
theorem rootSupport {V W : Type*} [Zero V] [Zero W]
    (p g δ a b scale : K) (u v : V)
    (F G : V → W) (hf : F 0 = 0) (hg : G 0 = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (eq : a*b = scale * δ) (h : δ = 0)
    (inj : p ≠ 0 → g ≠ 0 → Function.Injective F ∧ Function.Injective G)
    (forward : a = 0 → F u = 0) (reverse : b = 0 → G v = 0) :
    p = 0 ∨ g = 0 := by
  by_contra! bad
  obtain ⟨fi,gi⟩ := inj bad.1 bad.2
  rw [h,mul_zero] at eq
  rcases mul_eq_zero.mp eq with e|e
  · exact hu (fi ((forward e).trans hf.symm))
  exact hv (gi ((reverse e).trans hg.symm))

theorem wronskianLoss {F H W : K[X]} (a : K) (w : W ≠ 0)
    (e : W = derivative F * H - F * derivative H) :
    rootMultiplicity a F ≤ rootMultiplicity a W + 1 := by
  have h := pow_rootMultiplicity_dvd F a
  have b : rootMultiplicity a F - 1 ≤ rootMultiplicity a W := by
    apply (le_rootMultiplicity_iff w).mpr
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd h) _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h) _)
  omega

theorem multiplicityBound (s : Finset K) (W : K[X]) :
    ∑ a ∈ s, rootMultiplicity a W ≤ W.natDegree := by
  classical
  have h : (∑ a ∈ s ∪ W.roots.toFinset, rootMultiplicity a W) = W.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq W.roots]
    simp only [count_roots]
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro a _ hn
    rw [← count_roots,Multiset.count_eq_zero]
    simpa using hn
  exact (Finset.sum_le_sum_of_subset (Finset.subset_union_left (s₂ := W.roots.toFinset))).trans
    (h.le.trans (card_roots' W))

theorem shiftedOrder {W : K[X]} (a e : K) (w : W ≠ 0)
    (period : W.comp (X - C e) = W) :
    rootMultiplicity a W ≤ rootMultiplicity (a+e) W := by
  apply (le_rootMultiplicity_iff w).mpr
  have d := pow_rootMultiplicity_dvd W a
  obtain ⟨q,hq⟩ := d
  have c := congrArg (fun p : K[X] => p.comp (X - C e)) hq
  rw [period,mul_comp,pow_comp,sub_comp,X_comp,C_comp] at c
  rw [show X - C e - C a = X - C (a+e) by rw [map_add]; ring] at c
  exact ⟨_,c⟩

theorem doubledDeficit [DecidableEq K] (s : Finset K)
    (F H W : K[X]) (e : K) (w : W ≠ 0)
    (wr : W = derivative F * H - F * derivative H)
    (period : W.comp (X - C e) = W)
    (sep : Disjoint s (s.image (fun a => a+e)))
    (total : ∑ a ∈ s, rootMultiplicity a F = F.natDegree) :
    2 * F.natDegree ≤ W.natDegree + 2 * s.card := by
  have h := multiplicityBound (s ∪ s.image (fun a => a+e)) W
  rw [Finset.sum_union sep, Finset.sum_image (by
    intro a _ b _ he
    exact add_right_cancel he)] at h
  have h₁ := Finset.sum_le_sum (s := s) (fun a _ => shiftedOrder a e w period)
  have h₂ := Finset.sum_le_sum (s := s) (fun a _ => wronskianLoss a w wr)
  rw [total,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at h₂
  omega

/-- The repeated-factor case and the separable case after Frobenius
extraction. d is the degree of the gcd; l is the degree of h. -/
theorem sixteenRootBudget (l d b roots degF degW : ℕ)
    (positive : 0 < l) (size : l ≤ 12) (cap : d ≤ l)
    (powers : (b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16))
    (div₁ : (2*b) ∣ l) (div₂ : (2*b) ∣ d)
    (support : 4*roots ≤ d+l)
    (total : b*degF+d = 16+l)
    (wr : b*(degW+2)+2*d ≤ 16+l)
    (count : 2*degF ≤ degW + 2*roots) :
    b = 4 ∧ l = 8 ∧ d = 8 ∧ roots = 4 := by
  rcases powers with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem lastSelf (w x y z : ℕ)
    (jump : w = 12) (left : w ≤ x+8) (right : w ≤ y+8)
    (strict : 1 ≤ z) (cover : x+y+z = 8) : False := by omega

end Char2Symplectic.Spectrum
