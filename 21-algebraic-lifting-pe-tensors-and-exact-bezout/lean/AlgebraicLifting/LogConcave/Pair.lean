import AlgebraicLifting.Convex.Minkowski

/-! Two free arguments in the volume polarization. All other arguments are
fixed by the family F. No interior assumption is imposed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}

variable {F : ι → Set (ι → ℝ)}

def pair (i j : ι) (F : ι → Set (ι → ℝ)) (P Q : Set (ι → ℝ)) : ℝ :=
  mixedVolume (update (update F j Q) i P)

theorem pair_nonneg (i j : ι) (h : ∀ k, Body (F k)) (p : Body P) (q : Body Q) :
    0 ≤ pair i j F P Q :=
  mixed_nonneg _ (update_body (update_body h j q) i p)

theorem pair_symm (hij : i ≠ j) (F : ι → Set (ι → ℝ)) (P Q : Set (ι → ℝ)) :
    pair i j F P Q = pair i j F Q P := by
  unfold pair
  rw [← mixed_perm (update (update F j P) i Q) (Equiv.swap i j)]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [hij.symm]
  by_cases hj : k = j
  · subst k
    simp [hi]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

theorem pair_add (i j : ι) (h : ∀ k, Body (F k)) (p : Body P) (q : Body Q) (z : Body Z) :
    pair i j F (P + Q) Z = pair i j F P Z + pair i j F Q Z :=
  mixed_add (update_body h j z) i p q

theorem pair_scale (i j : ι) (h : ∀ k, Body (F k)) (p : Body P) (z : Body Z)
    {t : ℝ} (ht : 0 ≤ t) : pair i j F (t • P) Z = t * pair i j F P Z :=
  mixed_smul (update_body h j z) i p ht

theorem pair_pencil (i j : ι) (h : ∀ k, Body (F k)) (p : Body P) (q : Body Q) (z : Body Z)
    {t : ℝ} (ht : 0 ≤ t) :
    pair i j F (P + t • Q) Z = pair i j F P Z + t * pair i j F Q Z := by
  rw [pair_add i j h p (q.smul _) z, pair_scale i j h q z ht]

/-- The diagonal reference body occupies every remaining slot. -/
def form (i j : ι) (R : Set (ι → ℝ)) := pair i j (fun _ => R)

theorem form_diag (i j : ι) (r : Body R) :
    form i j R R R = (Fintype.card ι).factorial * volume.real R := by
  simp only [form, pair, update_eq_self, mixedVolume_unmixed R r.convex r.ne]

theorem form_one (i j : ι) (R P : Set (ι → ℝ)) :
    form i j R P R = mixedCoeff R P 1 := by
  rw [coeff_one _ _ i, form, pair, update_eq_self]

theorem form_two (hij : i ≠ j) (R P : Set (ι → ℝ)) :
    form i j R P P = mixedCoeff R P 2 := by
  have he : pattern R P {i, j} = update (update (fun _ => R) j P) i P := by
    funext k
    by_cases h : k = i <;> simp [pattern, h, update_apply]
  simpa only [card_insert_of_notMem (show i ∉ ({j} : Finset ι) by simpa using hij),
    card_singleton, he, form, pair] using (mixedCoeff_card R P {i, j}).symm

theorem form_support (hij : i ≠ j) (r : Body R) (p : Body P) :
    form i j R R R * form i j R P P ≤ form i j R P R ^ 2 := by
  let : Nonempty ι := ⟨i⟩
  rw [form_diag i j r, form_two hij, form_one]
  apply minkowski_second r p
  have hc := card_le_univ ({i, j} : Finset ι)
  simpa [hij] using hc

end AlgebraicLifting.LogConcave
