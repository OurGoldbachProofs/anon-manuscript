import AlgebraicLifting.Intersection.NewtonProduct
import AlgebraicLifting.MixedVolume.Hilbert

/-! # The exact two-row Hilbert difference for relatively prime equations -/
noncomputable section
namespace AlgebraicLifting.Intersection.Strict
open MixedVolume MvPolynomial Finset
open scoped Pointwise

variable {K : Type} [Field K]
    {P : Fin 2 → MixedVolume.Poly (Fin 2)} {B : Set (Fin 2 → ℝ)}
    {f : Fin 2 → MvPolynomial (Fin 2) K}

def first (P : Fin 2 → MixedVolume.Poly (Fin 2)) (B : Set (Fin 2 → ℝ))
    (f : Fin 2 → MvPolynomial (Fin 2) K) :=
  addRow (space K P B) (fun _ => ⊥) 0 (f 0)

def both (P : Fin 2 → MixedVolume.Poly (Fin 2)) (B : Set (Fin 2 → ℝ))
    (f : Fin 2 → MvPolynomial (Fin 2) K) :=
  addRow (space K P B) (first P B f) 1 (f 1)

theorem first_eq (n : Fin 2 →₀ ℕ) :
    first P B f (n + step 0) = (space K P B n).map (LinearMap.mulLeft K (f 0)) := by
  rw [first, addRow_step, bot_sup_eq]

theorem first_le (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) :
    first P B f ≤ space K P B :=
  (stable_space K P B).addRow_le (fun _ => bot_le) (hs 0)

theorem both_le (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) :
    both P B f ≤ space K P B :=
  (stable_space K P B).addRow_le (first_le hs) (hs 1)

theorem first_regular (hc : IsCompact B) (hv : Convex ℝ B)
    (hb : ∃ x, embed x ∈ B) (h0 : f 0 ≠ 0)
    (he : (P 0).body = hull ((f 0).support.image Finsupp.equivFunOnFinite))
    (hr : IsRelPrime (f 0) (f 1)) (n : Fin 2 →₀ ℕ) :
    RegularAt (space K P B) (first P B f) 1 (f 1) (n + step 0) := by
  intro q hq h
  rw [add_right_comm, first_eq] at h
  obtain ⟨r,_,her⟩ := h
  obtain ⟨p,rfl⟩ := hr.dvd_of_dvd_mul_left (show f 0 ∣ f 1 * q from ⟨r,her.symm⟩)
  rw [first_eq]
  refine ⟨p,?_,rfl⟩
  have hc' : Convex ℝ (cell P B n) :=
    hv.add (convex_sum _ (fun i _ => (P i).conv.smul (n i : ℝ)))
  obtain ⟨u,hu⟩ := cell_has_lattice P hb n
  apply newton_cancel (f 0) p h0 _ (cell_compact P hc n) hc' ⟨_,hu⟩
  rwa [space, cell_step, he] at hq

theorem first_dimension (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : IsCompact B) (h0 : f 0 ≠ 0) (n : Fin 2 →₀ ℕ) :
    (dimension (space K P B) (first P B f) (n + step 0) : ℝ) =
      diff {0} (fun k => (latticeCount (cell P B k) : ℝ)) n := by
  let D : Family (Fin 2) K := fun _ => ⊥
  have hd : Stable P D := by
    intro _ _ _ _ p hp
    simp_all only [D, Submodule.mem_bot, mul_zero]
  have h := dimension_row (stable_space _ _ _) hd (fun _ => bot_le) (space_finite _ _ hc)
    (hs 0) (n := n) (fun p _ hp => (show p = 0 from
      (mul_eq_zero.mp (show f 0 * p = 0 from hp)).resolve_left h0))
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_add] at h'
  have hD (k) : dimension (space K P B) D k = latticeCount (cell P B k) := by
    rw [dimension, space, slice_rank]; simp [D]
  rw [hD, hD] at h'
  rw [← insert_empty_eq, diff_insert (notMem_empty _), diff_empty, diff_empty]
  exact eq_sub_of_add_eq h'

theorem two_difference (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : IsCompact B) (hv : Convex ℝ B) (hb : ∃ x, embed x ∈ B) (h0 : f 0 ≠ 0)
    (he : (P 0).body = hull ((f 0).support.image Finsupp.equivFunOnFinite))
    (hr : IsRelPrime (f 0) (f 1)) (n : Fin 2 →₀ ℕ) :
    (dimension (space K P B) (both P B f) (n + step 0 + step 1) : ℝ) =
      diff univ (fun k => (latticeCount (cell P B k) : ℝ)) n := by
  have hj : Stable P (first P B f) := by
    apply (stable_space _ _ _).extend
    intro _ _ _ _ p hp
    simp_all only [Submodule.mem_bot,mul_zero]
  have h := dimension_row (stable_space _ _ _) hj (first_le hs) (space_finite _ _ hc)
    (hs 1) (first_regular hc hv hb h0 he hr n)
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_add, first_dimension hs hc h0, add_right_comm n, first_dimension hs hc h0] at h'
  rw [add_right_comm n, show (univ : Finset (Fin 2)) = insert 1 {0} by decide, diff_insert (by decide)]
  exact eq_sub_of_add_eq h'

end AlgebraicLifting.Intersection.Strict
