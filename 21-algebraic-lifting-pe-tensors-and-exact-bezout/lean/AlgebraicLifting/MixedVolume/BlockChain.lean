import AlgebraicLifting.MixedVolume.Minkowski
import AlgebraicLifting.MixedVolume.BlockSlice
import AlgebraicLifting.MixedVolume.BlockExamples

/-! # Triangular systems and a four-variable chain

If the first polytope is a unit segment parallel to the first coordinate,
mixed volume reduces to mixed volume after dropping this coordinate.
The conclusion iterates for triangular families of Newton polytopes. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MeasureTheory Finset
open scoped Pointwise
variable {n : ℕ}

theorem mixedVolume_axis (P : Fin (n+1) → Set (Fin (n+1) → ℝ))
    (hc : ∀ i, IsCompact (P i)) (hv : ∀ i, Convex ℝ (P i))
    (k : ℕ) (h : P 0 = hull {Pi.single 0 k, Pi.single 0 (k+1)}) :
    mixedVolume P = mixedVolume (fun i => dropFirst n '' P i.succ) := by
  have he : (univ : Finset (Fin (n+1))) = insert 0 (univ.image (@Fin.succ n)) := by
    rw [Fin.univ_succ, cons_eq_insert, map_eq_image]
    rfl
  have hn (s : Finset (Fin n)) : 0 ∉ s.image Fin.succ := by simp
  rw [mixedVolume, mixedVolume, he, sum_powerset_insert (hn univ), powerset_image,
    ← sum_add_distrib, sum_image (image_injective (Fin.succ_injective n)).injOn]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.card ≤ n := by simpa using card_le_univ s
  have ht : n + 1 - s.card = n - s.card + 1 := by omega
  rw [sum_insert (hn s), h, volume_axis k (compact_sum P hc _) (convex_sum P (fun i _ => hv i)),
    card_insert_of_notMem (hn s), card_image_of_injective _ (Fin.succ_injective n),
    sum_image (Fin.succ_injective n).injOn, Set.image_finsetSum,
    Fintype.card_fin, Fintype.card_fin, ht, Nat.add_sub_add_right, pow_succ]
  ring

def strip (i : Fin n) (x : Fin n → ℕ) : Fin n → ℕ :=
  fun j => if j < i then 0 else x j

def dropCoord (x : Fin (n+1) → ℕ) : Fin n → ℕ := fun i => x i.succ

theorem dropFirst_hull (V : Finset (Fin (n+1) → ℕ)) :
    dropFirst n '' hull V = hull (V.image dropCoord) := by
  rw [hull, LinearMap.image_convexHull, hull, coe_image, Set.image_image, Set.image_image]
  rfl

theorem strip_dropCoord (i : Fin n) (x : Fin (n+1) → ℕ) :
    strip i (dropCoord x) = dropCoord (strip i.succ x) := by
  ext j
  simp [strip, dropCoord]

theorem dropCoord_single (i : Fin n) (a : ℕ) :
    dropCoord (Pi.single i.succ a) = Pi.single i a := by
  ext j
  simp [dropCoord, Pi.single_apply]

/-- Triangular families with one unit step at each stage. Exponents in
the preceding coordinates can be arbitrary. -/
theorem mixedVolume_triangular (V : Fin n → Finset (Fin n → ℕ)) (k : Fin n → ℕ)
    (h : ∀ i, (V i).image (strip i) = {Pi.single i (k i), Pi.single i (k i + 1)}) :
    mixedVolume (fun i => hull (V i)) = 1 := by
  induction n with
  | zero =>
    have he : (fun i => hull (V i)) =
        (fun i : Fin 0 => hull {0, Pi.single i 1}) := funext fun i => Fin.elim0 i
    rw [he, mixedVolume_axes]
  | succ n ih =>
    have hz : strip (0 : Fin (n+1)) = id := by ext; simp [strip]
    have h0 := h 0
    rw [hz, image_id] at h0
    rw [mixedVolume_axis _ (fun _ => compact_hull _) (fun _ => convex_convexHull _ _)
      (k 0) (congrArg hull h0)]
    simp_rw [dropFirst_hull]
    apply ih _ (fun i => k i.succ)
    intro i
    have he : strip i ∘ dropCoord = dropCoord ∘ strip i.succ := funext (strip_dropCoord i)
    rw [image_image, he, ← image_image, h]
    simp only [image_insert, image_singleton, dropCoord_single]

/-- Supports of `X₀² - X₀`, then `Xᵢ - Xᵢ₋₁⁴ - 1` for three successive rows. -/
def chain : Fin 4 → Finset (Fin 4 → ℕ) :=
  ![{Pi.single 0 1, Pi.single 0 2},
    {0, Pi.single 0 4, Pi.single 1 1},
    {0, Pi.single 1 4, Pi.single 2 1},
    {0, Pi.single 2 4, Pi.single 3 1}]

theorem mixedVolume_chain : mixedVolume (fun i => hull (chain i)) = 1 := by
  apply mixedVolume_triangular chain ![1,0,0,0]
  decide

end AlgebraicLifting.MixedVolume
