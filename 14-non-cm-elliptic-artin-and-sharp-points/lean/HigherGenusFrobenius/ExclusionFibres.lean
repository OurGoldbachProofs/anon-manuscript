import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.ExclusionFibres

/-- Character sum computing minus the trace of the curve y² = x³ - x. -/
noncomputable def cmSum (p : ℕ) [Fact (Nat.Prime p)] : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x^3-x)

theorem inert_sum (p : ℕ) [Fact (Nat.Prime p)] (hp : p%4 = 3) : cmSum p = 0 := by
  have hv : legendreSym p (-1) = -1 := by
    rw [legendreSym.eq_neg_one_iff, Int.cast_neg, Int.cast_one,
      ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hp
  unfold legendreSym at hv
  rw [Int.cast_neg, Int.cast_one] at hv
  let f := fun x : ZMod p => quadraticChar (ZMod p) (x^3-x)
  have e : ∑ x, f x = ∑ x, -f x := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) f]
    apply Finset.sum_congr rfl
    intro x _
    change quadraticChar (ZMod p) ((-x)^3 - -x) = -f x
    rw [show (-x)^3 - -x = -1 * (x^3-x) by ring, map_mul, hv, neg_one_mul]
  rw [Finset.sum_neg_distrib] at e
  change (∑ x, f x) = 0
  omega

theorem split_nonzero (p a : ℤ) (hp : p%4 = 1) (ht : 4 ∣ p+1-a) : a ≠ 0 := by
  omega

theorem cm_density {p : ℕ → ℕ} {a : ℕ → ℤ} {total : ℕ → ℝ}
    (h : ∀ i, a i = 0 ↔ p i % 4 = 3)
    (density : Filter.Tendsto
      (fun n => ((Finset.range n).filter (fun i => p i % 4 = 3)).card / total n)
      Filter.atTop (nhds (1/2 : ℝ))) :
    Filter.Tendsto (fun n => ((Finset.range n).filter (fun i => a i = 0)).card / total n)
      Filter.atTop (nhds (1/2 : ℝ)) := by
  simpa only [h] using density

theorem twist_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d : F) (f : F → F) :
    (∑ x : F, quadraticChar F (d * f x)) =
      quadraticChar F d * ∑ x : F, quadraticChar F (f x) := by
  simp only [map_mul, Finset.mul_sum]

theorem twist_coincidence (t χ : ℤ) :
    χ*t = t ↔ χ = 1 ∨ t = 0 := by
  rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, sub_eq_zero]

theorem same_fibre {ι : Type} (t u : ι → ℤ) (s : Finset ι) (h : ∀ i ∈ s, t i = u i) :
    (s.filter fun i => t i = u i).card = s.card := by
  rw [Finset.filter_true_of_mem h]

theorem two_inert (p : ℕ) (hp : p%12 = 11) : p%4 = 3 ∧ p%3 = 2 := by omega

theorem fourfold_ranks :
    2^3 = 8 ∧ 3*(2^2-1) = 9 ∧ 1+3*(2^2-1) = 10 ∧
    10 < 2*4^2+4 ∧ 9 < 36 ∧ 10 < 37 := by decide

theorem norm_rigid (g p q : ℕ) (hg : 0 < g) (v : p^g = q^g) : p = q :=
  (Nat.pow_left_inj hg.ne').mp v

theorem polynomial_cap {ι : Type} (s : Finset ι) (N : ι → ℕ) (c g d : ℕ)
    (hg : 0 < g) (h : ∀ i ∈ s, (N i)^g = c)
    (fib : ∀ q, (s.filter (fun i => N i = q)).card ≤ d) : s.card ≤ d := by
  rcases s.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  have e : s.filter (fun j => N j = N i) = s :=
    Finset.filter_true_of_mem fun j hj => norm_rigid g _ _ hg ((h j hj).trans (h i hi).symm)
  simpa only [e] using fib (N i)

theorem torsion_filter (m p t : ℤ) :
    m ∣ p + 1 - t ↔ t ≡ p + 1 [ZMOD m] := by
  rw [Int.modEq_iff_dvd]

theorem weil_walls :
    (6:ℤ)^2 > 4*5 ∧ (¬ ∃ z : ℤ, 2*z = 1) ∧ ¬ (2:ℤ) ∣ 1 := by
  norm_num
  omega

theorem index_obstruction (multiplicity : ℕ) (h : 2 ∣ multiplicity) :
    multiplicity ≠ 1 := by omega

theorem noncyclic (m : ℕ) (hm : 1 < m) (h : m^2 ∣ m) : False := by
  have h1 := Nat.le_of_dvd (by omega : 0 < m) h
  nlinarith only [h1,hm]

theorem repeated_torsion {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (m : ℕ)
    (bound : (Finset.univ.filter fun g : G => g^m = 1).card ≤ m)
    (full : m^2 ≤ (Finset.univ.filter fun g : G => g^m = 1).card)
    (hm : 1 < m) : False := by
  have h := full.trans bound
  nlinarith only [h,hm]

end HigherGenusFrobenius.ExclusionFibres
