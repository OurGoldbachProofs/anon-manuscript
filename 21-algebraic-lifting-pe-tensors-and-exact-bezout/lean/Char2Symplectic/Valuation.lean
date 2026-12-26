import Char2Symplectic.ArcColumns
import Char2Symplectic.FourthJet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Polynomial Matrix

variable {I K : Type} [Field K] [Fintype I] [DecidableEq I]

/-- A common denominator may already have been cleared. In a basis
starting with the kernel, every selected column vanishes to order k. -/
theorem columnOrder (M : Matrix I I K[X]) (s : Finset I) (k : ℕ)
    (cols : ∀ j ∈ s, ∀ i, X^k ∣ M i j) : X^(k*s.card) ∣ M.det := by
  classical
  rw [det_apply]
  apply Finset.dvd_sum
  intro σ _
  have part : X^(k*s.card) ∣ ∏ j ∈ s, M (σ j) j := by
    have h := Finset.prod_dvd_prod_of_dvd (fun _ => (X : K[X])^k)
      (fun j => M (σ j) j) (s := s) (fun j hj => cols j hj (σ j))
    rwa [Finset.prod_const,← pow_mul] at h
  have full : X^(k*s.card) ∣ ∏ j, M (σ j) j :=
    part.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ s))
  obtain ⟨p,hp⟩ := full
  rw [hp]
  exact ⟨_,(mul_smul_comm _ _ _).symm⟩

theorem kerBudget (M : Matrix I I K[X]) (s : Finset I) (k b : ℕ)
    (cols : ∀ j ∈ s, ∀ i, X^k ∣ M i j)
    (nz : M.det ≠ 0) (ord : rootMultiplicity 0 M.det = (k-1)*b) :
    k * s.card ≤ (k-1)*b := by
  rw [← ord,le_rootMultiplicity_iff nz,map_zero,sub_zero]
  exact columnOrder M s k cols

theorem doubleChain (k n : ℕ) (large : 3 ≤ k) (root : 0 < n)
    (bound : k*n ≤ (k-1)*2) : n = 1 := by
  by_contra bad
  have := Nat.mul_le_mul_left k (show 2 ≤ n by omega)
  omega

theorem fourthChains (parts : List ℕ) (positive : ∀ a ∈ parts, 0 < a)
    (mass : parts.sum = 4) (bound : 3 * parts.length ≤ 2*4) :
    parts = [4] ∨ parts = [3,1] ∨ parts = [1,3] ∨ parts = [2,2] := by
  rcases parts with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩
  all_goals simp at mass bound positive ⊢
  all_goals omega

/-- Raw degree, inseparability, shifted support and ramification bounds
in dimension thirty-two. No existence of a polynomial is asserted. -/
theorem thirtyTwoLoss (l d b n degF degW : ℕ)
    (positive : 0 < l) (size : l ≤ 28) (cap : d ≤ l)
    (powers : b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16)
    (div₁ : 2*b ∣ l) (div₂ : 2*b ∣ d)
    (support : 4*n ≤ d+l)
    (total : b*degF+d = 32+l)
    (wr : b*(degW+2)+2*d ≤ 32+l)
    (count : 2*degF ≤ degW + 2*n) (distinct : n ≤ degF) :
    (b = 4 ∧ ((l = 16 ∧ d = 16 ∧ (n = 7 ∨ n = 8)) ∨
      (l = 24 ∧ ((d = 8 ∧ n = 8) ∨ (d = 16 ∧ 8 ≤ n ∧ n ≤ 10) ∨
        (d = 24 ∧ n = 8))))) ∨
    (b = 8 ∧ l = 16 ∧ (d = 0 ∨ d = 16) ∧ n = 4) := by
  rcases powers with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

/-- At a double zero the Wronskian loses two orders in characteristic
two. With a nonzero period the translated loss is disjoint. -/
theorem evenRootLoss [CharP K 2] {F H W : K[X]} (a e : K)
    (ne : e ≠ 0) (nw : W ≠ 0)
    (wr : W = derivative F * H - F * derivative H)
    (period : W.comp (X - C e) = W)
    (d : (X-C a)^2 ∣ F) : 4 ≤ W.natDegree := by
  classical
  have drop : 2 ≤ rootMultiplicity a W := by
    rw [le_rootMultiplicity_iff nw,wr]
    refine dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left d _)
    obtain ⟨p,hp⟩ := d
    rw [hp,derivative_mul,derivative_pow]
    simp [CharTwo.two_eq_zero]
  have shifted := shiftedOrder a e nw period
  have sum := multiplicityBound {a,a+e} W
  have diff : a ≠ a+e := fun h => ne (add_left_cancel ((add_zero a).trans h).symm)
  rw [Finset.sum_pair diff] at sum
  omega

end Char2Symplectic.Spectrum
