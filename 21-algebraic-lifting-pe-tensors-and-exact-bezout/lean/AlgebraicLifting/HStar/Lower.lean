import AlgebraicLifting.HStar.Boundary
import AlgebraicLifting.HStar.Monotonicity

/-! Relative endpoint inequalities for the Ehrhart numerator. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Module
variable {ι J : Type} [Fintype ι] [Fintype J] {P : Set (ι → ℝ)}

theorem lattice_chart (hp : IntegralHull P) {a : ι → ℤ} (ha : embedZ a ∈ P)
    (hc : Convex ℝ P) [IsZLattice ℝ (induced (affineSpan ℝ P).direction)]
    (b : Basis J ℤ (induced (affineSpan ℝ P).direction)) :
    ∃ Q : Set (J → ℝ), IntegralHull Q ∧ (interior Q).Nonempty ∧ dim P = Fintype.card J ∧
      hStar P = hStar Q ∧ ∀ t, 0 < t → count (intrinsicInterior ℝ P) t = count (interior Q) t := by
  have h₀ : embedZ a ∈ standardGrid ι := (mem_standardGrid _).mpr ⟨_,rfl⟩
  obtain ⟨Q,L,hq,hne,hi,hL,hr,he⟩ :=
    affine_chart hp ⟨_,ha⟩ (subset_affineSpan _ _ ha) h₀ hc b
  have hcounts (t : ℕ) : count P t = count Q t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [count_zero ⟨_,ha⟩,count_zero (hne.mono interior_subset)]
    rw [← hr,embed_count L hi hL h₀ _ ht]
  obtain ⟨hd,hh⟩ := same_counts hp hq ⟨_,ha⟩ (hne.mono interior_subset) hcounts
  have hcv : Convex ℝ Q := by obtain ⟨_,_,rfl⟩ := hq; exact convex_convexHull _ _
  exact ⟨Q,hq,hne,hd.trans (full_dim hcv hne),hh,
    fun t ht => by rw [← he,embed_count L hi hL h₀ _ ht]⟩

theorem exists_chart (hp : IntegralHull P) (hn : P.Nonempty) :
    ∃ (β : Type) (_ : Fintype β) (Q : Set (β → ℝ)),
      IntegralHull Q ∧ (interior Q).Nonempty ∧ dim P = Fintype.card β ∧
      hStar P = hStar Q ∧ ∀ t, 0 < t → count (intrinsicInterior ℝ P) t = count (interior Q) t := by
  obtain ⟨V,hv,rfl⟩ := hp
  obtain ⟨a,ha⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp hn)
  let _ := integral_direction ha
  refine ⟨_,_,lattice_chart ⟨V,hv,rfl⟩ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ ha))
    (convex_convexHull _ _) (Free.chooseBasis ℤ _)⟩

theorem top_le_one (hp : IntegralHull P) (hn : P.Nonempty) (hd : 1 ≤ dim P) :
    (hStar P).coeff (dim P) ≤ (hStar P).coeff 1 := by
  obtain ⟨β,_,Q,hq,hi,he,hh,ht⟩ := exists_chart hp hn
  let _ : Nonempty β := Fintype.card_pos_iff.mp (he ▸ hd)
  rw [coeff_top hp hn,ht 1 one_pos,hh,coeff_one hq (hi.mono interior_subset)]
  have hc := grid_boundary_card hq (hi.mono interior_subset)
  have h : (dim Q : ℝ) + 1 + count (interior Q) 1 ≤ count Q 1 := by exact_mod_cast hc
  linarith

omit [Fintype ι] in
theorem interior_nonempty (hi : 0 < count (intrinsicInterior ℝ P) 1) : P.Nonempty := by
  rw [count_one] at hi
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hi).1
  exact ⟨embedZ x,intrinsicInterior_subset hx⟩

/-- The upper endpoint of Hibi's lower bounds, in arbitrary relative
dimension. The proof uses interior lattice sums in the second dilation. -/
theorem hibi_penultimate (hp : IntegralHull P) (hd : 2 ≤ dim P)
    (hi : 0 < count (intrinsicInterior ℝ P) 1) :
    (hStar P).coeff 1 ≤ (hStar P).coeff (dim P - 1) := by
  obtain ⟨β,_,Q,hq,_,he,hh,ht⟩ := exists_chart hp (interior_nonempty hi)
  rw [hh,he]
  rw [ht 1 one_pos] at hi
  exact hibi_ambient hq (he ▸ hd) hi

theorem hibi_first (hp : IntegralHull P) (hd : 1 ≤ dim P)
    (hi : 0 < count (intrinsicInterior ℝ P) 1) : 1 ≤ (hStar P).coeff 1 := by
  have hn := interior_nonempty hi
  apply le_trans _ (top_le_one hp hn hd)
  rw [coeff_top hp hn]
  exact_mod_cast hi

/-- All Hibi indices through dimension three. -/
theorem hibi_low_dimension (hp : IntegralHull P) (hd : dim P ≤ 3)
    (hi : 0 < count (intrinsicInterior ℝ P) 1)
    {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ dim P - 1) :
    (hStar P).coeff 1 ≤ (hStar P).coeff i := by
  rcases (show i = 1 ∨ i = dim P - 1 by omega) with rfl|he
  · exact le_rfl
  rw [he]
  exact hibi_penultimate hp (by omega) hi

end AlgebraicLifting.HStar
