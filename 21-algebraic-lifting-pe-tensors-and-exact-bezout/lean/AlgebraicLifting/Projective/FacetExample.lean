import AlgebraicLifting.Projective.FacetPowers

/-! # A sharp three-dimensional deficit in all characteristics

Two planes cut out the diagonal. The quadratic restricts to a linear
polynomial there. The remaining projective point is at infinity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace Facet
open Intersection Finset
open scoped Pointwise

variable {K : Type} [Field K]


namespace Diagonal

def rows (K : Type) [Field K] : Fin 3 → MvPolynomial (Fin 3) K :=
  ![X 0 - X 2, X 1 - X 2, (X 2 - 1) - (X 2 ^ 2 - X 0 ^ 2)]

def degrees : Fin 3 → ℕ := ![1,1,2]

def polytopes (i : Fin 3) := simplexPoly (Fin 3) (degrees i)

theorem supported (K : Type) [Field K] (i : Fin 3) :
    rows K i ∈ MixedVolume.slice K (polytopes i).body := by
  have h (d : ℕ) (hd : 1 ≤ d) (j : Fin 3) :
      X j ∈ MixedVolume.slice K (simplexPoly (Fin 3) d).body := by
    simpa using power_mem (K := K) hd j
  have h₁ : 1 ∈ MixedVolume.slice K (simplexPoly (Fin 3) 2).body := by
    simpa using power_mem (K := K) (show 0 ≤ 2 by decide) (0 : Fin 3)
  fin_cases i
  · exact Submodule.sub_mem _ (h 1 le_rfl 0) (h 1 le_rfl 2)
  · exact Submodule.sub_mem _ (h 1 le_rfl 1) (h 1 le_rfl 2)
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (h 2 (by decide) 2) h₁)
    (Submodule.sub_mem _ (power_mem le_rfl 2) (power_mem le_rfl 0))

theorem volume : mixedVolume (fun i => (polytopes i).body) = 2 := by
  simp_rw [polytopes, simplex_body, mixedVolume_dilated_simplex]
  norm_num [Fin.prod_univ_succ, degrees]

theorem torus (x : Fin 3 → K) : TorusZero (rows K) x ↔ x = 1 := by
  constructor
  · intro h
    have h₀ := h.2 0
    have h₁ := h.2 1
    have h₂ := h.2 2
    simp [rows,sub_eq_zero] at h₀ h₁ h₂
    rw [h₀, sub_self, sub_eq_zero] at h₂
    funext i
    fin_cases i
    · exact h₀.trans h₂
    · exact h₁.trans h₂
    exact h₂
  rintro rfl
  refine ⟨fun _ => one_ne_zero,fun i => ?_⟩
  fin_cases i <;> simp [rows]

theorem ordinary_simple (K : Type) [Field K] :
    IsIsolatedZero (rows K) 1 ∧ MixedVolume.multiplicity (rows K) 1 = 1 := by
  apply Intersection.simple_isolated_multiplicity _ _ ((torus (K := K) _).mpr rfl).2
  simp [Matrix.det_fin_three, rows, pderiv_X]

theorem bad (K : Type) [Field K] :
    TorusZero (faceRows polytopes (rows K) (fun _ => -1)) 1 := by
  apply (infinity_zero_iff (d := degrees) (fun i => simplex_body _) (supported K) _).mpr
  refine ⟨fun _ => one_ne_zero,fun i => ?_⟩
  fin_cases i <;> simp [completion, degrees, rows, complete_sub, complete_X, complete_X_pow,
    complete_one (ι := Fin 3) _ 0, infinityPoint]

theorem at_infinity_simple (x : Fin 3 → K) :
    InvertibleChart (completion degrees (rows K)) (infinityPoint x) (.inr 2) := by
  let k := fun _ : Unit => (Sum.inr (2 : Fin 3) : Unit ⊕ Fin 3)
  have he : affineCoordinates (label (Fin 3)) k (infinityPoint x) 2 = 0 := by
    simp [affineCoordinates, freePart, switch, k, normalize, rescale, infinityPoint, label]
  let g := affineRows (label (Fin 3)) k (completion degrees (rows K))
  have hg : g = ![X 0 - 1,X 1 - 1,(X 2 - X 2 ^ 2) - (1 - X 0 ^ 2)] := by
    funext i
    fin_cases i <;> simp [g,k,affineRows,completion,rows,degrees,complete_sub,
      complete_X,complete_X_pow,complete_one (ι := Fin 3) _ 0,dehom,switch,
      Equiv.swap_apply_def,label]
  change (Matrix.of fun i j => eval (affineCoordinates (label (Fin 3)) k (infinityPoint x))
    (pderiv j (g i))).det ≠ 0
  rw [hg]
  simp [Matrix.det_fin_three, pderiv_X, he]

theorem nonzero_coordinates {y : Unit ⊕ Fin 3 → K} (hn : ∃ j, y j ≠ 0)
    (hy : ∀ i, eval y (completion degrees (rows K) i) = 0) :
    ∀ i, y (.inr i) ≠ 0 := by
  have h₀ := hy 0
  have h₁ := hy 1
  have h₂ := hy 2
  simp [completion, degrees, rows, complete_sub, complete_X, complete_X_pow,
    complete_one (ι := Fin 3) _ 0, sub_eq_zero] at h₀ h₁ h₂
  have hj : y (.inr 2) ≠ 0 := by
    intro he
    rw [h₀, he] at h₂
    have hu : y (.inl ()) = 0 := by simpa using h₂
    obtain ⟨j,hj⟩ := hn
    apply hj
    cases j with
    | inl u => cases u; exact hu
    | inr i => fin_cases i <;> simp [h₀,h₁,he]
  intro i
  fin_cases i <;> simp [h₀,h₁,hj]

/-- Every bad nonzero weight is a negative multiple of the all-ones vector. -/
theorem only_opposite {w : Fin 3 → ℤ} (hw : w ≠ 0) {x : Fin 3 → K}
    (hx : TorusZero (faceRows polytopes (rows K) w) x) :
    ∃ b < 0, w = fun _ => b := by
  obtain ⟨b,hb⟩ := minimum_exists w
  have hy (i) : eval (boundary w b x) (completion degrees (rows K) i) = 0 :=
    (eval_initialForm (simplex_body _) (supported K i) hb x).symm.trans (hx.2 i)
  have hn := nonzero_coordinates (boundary_nonzero hb hx.1) hy
  have he : w = fun _ => b := by
    funext i
    by_contra h
    exact hn i (ite_eq_right h)
  refine ⟨b,lt_of_le_of_ne (hb.1 (.inl ())) ?_,he⟩
  intro h
  change b = 0 at h
  rw [h] at he
  exact hw he

theorem count_at_most_one (Z : Finset (Fin 3 → K))
    (ht : ∀ x ∈ Z, TorusZero (rows K) x) : ∑ x ∈ Z, MixedVolume.multiplicity (rows K) x ≤ 1 := by
  have hi (x) (hx : x ∈ Z) : IsIsolatedZero (rows K) x := by
    rw [(torus x).mp (ht x hx)]
    exact (ordinary_simple K).1
  have h := infinity_deficit (P := polytopes) (d := degrees) (fun i => simplex_body _) (supported K)
    (bad K) (at_infinity_simple 1) Z ht hi
  rw [volume] at h
  exact_mod_cast (show ((∑ x ∈ Z, MixedVolume.multiplicity (rows K) x : ℕ) : ℝ) ≤ 1 by
    linarith only [h])

theorem sharp (K : Type) [Field K] :
    ((∑ x ∈ ({1} : Finset (Fin 3 → K)), MixedVolume.multiplicity (rows K) x : ℕ) : ℝ) + 1 =
      mixedVolume (fun i => (polytopes i).body) := by
  rw [sum_singleton,(ordinary_simple K).2,volume]
  norm_num

end Diagonal

end Facet

end AlgebraicLifting.Projective
