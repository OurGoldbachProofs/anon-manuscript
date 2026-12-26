import AlgebraicLifting.Projective.AffineChart
import AlgebraicLifting.Projective.Jacobian

/-! # A double point at infinity and no common rational affine chart

The quartic U²V(U−V) over the two-element field vanishes at every rational
point of the projective line. The point [0 : 1] accounts for two units of length. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace BinaryQuartic

abbrev Coord := Unit ⊕ Unit

def quartic (_ : Unit) : MvPolynomial Coord (ZMod 2) :=
  X (.inl ()) ^ 2 * X (.inr ()) * (X (.inl ()) - X (.inr ()))

def points (s : Fin 3) : Coord → ZMod 2 :=
  Sum.elim (fun _ => if s = 2 then 0 else 1) (fun _ => if s = 0 then 0 else 1)

def selected (s : Fin 3) (_ : Unit) : Coord :=
  if s = 2 then .inr () else .inl ()

theorem degree (i : Unit) : BlockHomogeneous (Sum.elim id id) (fun _ => 4) (quartic i) := by
  intro j
  cases j
  let w := blockWeight (Sum.elim (id : Unit → Unit) id) ()
  have h (i : Coord) : IsWeightedHomogeneous w (X i : MvPolynomial Coord (ZMod 2)) 1 := by
    simpa [w, blockWeight] using isWeightedHomogeneous_X (ZMod 2) w i
  exact (((h (.inl ())).pow 2).mul (h (.inr ()))).mul ((h (.inl ())).sub (h (.inr ())))

theorem distinct (s r : Fin 3) (h : Proportional (Sum.elim id id) (points s) (points r)) :
    s = r := by
  have he := h (.inl ()) (.inr ()) rfl
  fin_cases s <;> fin_cases r <;> first | rfl | exact (by revert he; decide)

theorem no_common_chart : ¬ ∃ a, ∀ s, InChart (Sum.elim id id) a (points s) := by
  rintro ⟨a,ha⟩
  have h₀ := ha 0 ()
  have h₁ := ha 1 ()
  have h₂ := ha 2 ()
  simp [points,chartSum,Fintype.sum_sum_type,blockWeight] at h₀ h₁ h₂
  have h : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u + v = 0 := by decide
  exact h₁ (h _ _ h₀ h₂)

theorem selected_label (s : Fin 3) (j : Unit) :
    Sum.elim id id (selected s j) = j := Subsingleton.elim _ _

theorem selected_open (s : Fin 3) (j : Unit) : points s (selected s j) ≠ 0 := by
  decide +revert

abbrev rows (s : Fin 3) := affineRows id (selected s) quartic
abbrev atPoint (s : Fin 3) := affineCoordinates id (selected s) (points s)

theorem factor (s : Fin 3) :
    ∃ u : MvPolynomial Unit (ZMod 2), eval (atPoint s) u ≠ 0 ∧
      rows s () = (X () - C (atPoint s ())) ^ (if s = 2 then 2 else 1 : ℕ) * u := by
  refine ⟨if s = 0 then 1 - X () else if s = 1 then -X () else X () - 1, ?_⟩
  fin_cases s <;> simp [atPoint, affineCoordinates, freePart, normalize, rescale,
    rows, affineRows, dehom, quartic, switch, Equiv.swap_apply_def,
    selected, points, standardForm, chartSum, blockWeight]
  ring

theorem in_affine_charts (s : Fin 3) :
    IsIsolatedZero (rows s) (atPoint s) ∧ 0 < multiplicity (rows s) (atPoint s) := by
  obtain ⟨u,hu,he⟩ := factor s
  have hi : IsIsolatedZero (rows s) (atPoint s) := by
    constructor
    · rintro ⟨⟩
      rw [he]
      split <;> simp
    intro P hP hm hle
    have hv := hm ()
    rw [he] at hv
    have hd := hP.mem_of_pow_mem _ ((hP.mem_or_mem hv).resolve_right (fun h => hu (hle h)))
    refine le_antisymm hle ?_
    intro p hp
    obtain ⟨g,hg,_⟩ := Intersection.divided_row (atPoint s) p
    rw [show eval (atPoint s) p = 0 from hp,map_zero,sub_zero,Fintype.sum_unique] at hg
    rw [hg]
    exact P.mul_mem_left _ hd
  obtain ⟨ρ,_,_⟩ := local_residue hi.1
  have _ := hi.finite
  exact ⟨hi, (Module.finrank_pos_iff_of_free _ _).mpr ρ.toRingHom.domain_nontrivial⟩


theorem singular_at_infinity :
    (Matrix.of fun i j => eval (atPoint 2) (pderiv j (rows 2 i))).det = 0 := by
  obtain ⟨u,_,he⟩ := factor 2
  rw [Matrix.det_unique, Matrix.of_apply]
  change eval (atPoint 2) (pderiv () (rows 2 ())) = 0
  rw [he, ite_eq_left rfl, pow_two, pderiv_mul, pderiv_mul]
  simp

theorem coefficient : multihomCoeff (id : Unit → Unit) (fun _ _ => 4) = 4 := by
  rw [multihomCoeff_assignments, Fintype.sum_unique,
    show (default : Unit → Unit) = id from Subsingleton.elim .., ite_eq_left rfl,
    Fintype.prod_unique]

/-- The bound forces the isolated multiplicities to be exactly 1, 1 and 2. -/
theorem lengths :
    multiplicity (rows 0) (atPoint 0) = 1 ∧ multiplicity (rows 1) (atPoint 1) = 1 ∧
    multiplicity (rows 2) (atPoint 2) = 2 := by
  have h := dehomogenized_bezout (d := fun _ _ => 4) degree points selected
    selected_label selected_open (fun s => (in_affine_charts s).1) distinct
  rw [coefficient, Fin.sum_univ_three] at h
  change multiplicity (rows 0) (atPoint 0) + multiplicity (rows 1) (atPoint 1) +
    multiplicity (rows 2) (atPoint 2) ≤ 4 at h
  have hn : multiplicity (rows 2) (atPoint 2) ≠ 1 := fun he =>
    jacobian_of_length_one (in_affine_charts 2).1 he singular_at_infinity
  have h₀ := (in_affine_charts 0).2
  have h₁ := (in_affine_charts 1).2
  have h₂ := (in_affine_charts 2).2
  omega

end BinaryQuartic

end AlgebraicLifting.Projective
