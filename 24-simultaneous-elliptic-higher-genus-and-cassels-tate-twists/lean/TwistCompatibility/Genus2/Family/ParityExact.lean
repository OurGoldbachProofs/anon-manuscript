import TwistCompatibility.Genus2.Family.ParitySum
import TwistCompatibility.Genus2.Family.ParityQuadratic

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open Module Submodule LinearMap
local notation "𝔹" => ZMod 2

variable {d : ℤ} (S : Finset ℕ)

theorem permitted_place (hd : FreshTwist d) (p : ℕ) : permitted (signature d p) := by
  have h₅ := hd.2 5 (by decide)
  have h₁ := hd.2 11 (by decide)
  have h₆ := hd.2 61 (by decide)
  unfold signature
  split_ifs <;> simp only [permitted]
  all_goals subst p; simp only [oddIndex,h₅,h₁,h₆,↓reduceIte]; omega

theorem localization_rank (d : ℤ) (h₀ : 0 ∈ S) (h₂ : 2 ∈ S) :
    finrank 𝔹 (LinearMap.range (imageMap d S)) = ∑ p, (placesAt d S p).h := by
  rw [LinearMap.finrank_range_of_inj (image_injective d S), source_width, total_width d S h₀ h₂]

/-- Direct comparison in the full ambient space, with the same support in both fibers. -/
theorem localization_comparison (hd : FreshTwist d)
    (h : ∀ p ∈ [0,2,3,5,61], p ∈ S) (hs : ∀ p ∈ S, p = 0 ∨ p.Prime) :
    finrank 𝔹 (ker (matrixOn d S)) ≡
      finrank 𝔹 (LinearMap.range (imageMap d S) ⊓ productSpace (placesAt d S) reference :
        Submodule 𝔹 (Ambient (placesAt d S))) + ∑ p, codim (placesAt d S p) [MOD 2] := by
  rw [matrix_rank d S (image_injective d S)]
  let w := placesAt d S
  have hnd := sum_nondegenerate w (fun i => localPolar (w i)) (fun _ => polar_nondegenerate _)
  have pol := sum_polar w (fun i => localPolar (w i)) (fun _ => local_polarization _)
  refine product_comparison w _ hnd _ pol (localization_rank S d (h _ (by decide)) (h _ (by decide)))
    (image_quad d S h hs) ?_ ?_
  · intro x hx
    exact Finset.sum_eq_zero fun i _ => untwisted_quad _ _ (mem_pi.mp hx i (Set.mem_univ _))
  · intro x hx
    exact Finset.sum_eq_zero fun i _ =>
      (local_quad _ (permitted_place hd i.val)).2.2 _ (mem_pi.mp hx i (Set.mem_univ _))

/-- This also works after deleting any fresh places, without comparing
an unreduced integer matrix with a matrix over a different support. -/
theorem matrix_even (hd : FreshTwist d)
    (h : ∀ p ∈ [0,2,3,5,61], p ∈ S) (hs : ∀ p ∈ S, p = 0 ∨ p.Prime) :
    Even (finrank 𝔹 (ker (matrixOn d S))) := by
  have h₀ := h 0 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have he := plane_comparison (placesAt d S) (LinearMap.range (imageMap d S))
    (localization_rank S d h₀ h₂) (image_quad d S h hs)
    (fun i => local_quad _ (permitted_place hd i.val))
  have hdim : finrank 𝔹 (LinearMap.range (imageMap d S) ⊓ productSpace (placesAt d S) Place.B :
      Submodule 𝔹 (Ambient (placesAt d S))) = S.card * 2 := image_fixed d S
  rw [hdim,total_width d S h₀ h₂,← matrix_rank d S (image_injective d S),Nat.ModEq] at he
  have ht := Nat.even_iff.mp (total_plane d S h₀ h₃)
  rw [Nat.even_iff]
  omega

theorem retained_even (hd : FreshTwist d) (hn : d.natAbs ≠ 1) :
    Even (finrank 𝔹 (ker (matrixAt d d.natAbs.minFac))) :=
  matrix_even _ hd (retained_good hd hn).1 (retained_good hd hn).2

/-- Parity of the original normalized descent score on all fresh squarefree twists. -/
theorem sAlg_even (hd : FreshTwist d) : Even (sAlg d) := by
  have hn : d.natAbs ∉ 2 :: model.old := fun he => hd.2 _ he (dvd_refl _)
  by_cases hp : d.natAbs.Prime
  · exact prime_even hp hn
  simp only [squarefree_value hd.1,normalized,or_iff_left hn,ite_eq_right hp]
  split
  · rename_i hu
    rcases Int.natAbs_eq_iff.mp hu with h|h
    · rw [h]
      change Even (unreduced model charts 1 - 4)
      rw [signed_units.1]
      exact ⟨1,rfl⟩
    rw [h]
    change Even (unreduced model charts (-1) - 4)
    rw [signed_units.2]
    exact ⟨1,rfl⟩
  exact retained_even hd (by assumption)

/-- Exact mod-two comparison with the complete sum of local intersection codimensions. -/
theorem selmer_comparison (hd : FreshTwist d) :
    sAlg d ≡ sAlg 1 + total d [MOD 2] := by
  have a := Nat.even_iff.mp (sAlg_even hd)
  have b := Nat.even_iff.mp (sum_even hd)
  rw [base,Nat.ModEq]
  omega

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
