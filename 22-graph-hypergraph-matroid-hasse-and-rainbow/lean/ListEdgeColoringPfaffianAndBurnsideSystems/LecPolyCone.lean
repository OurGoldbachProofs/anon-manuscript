import Mathlib.RingTheory.MvPolynomial.Homogeneous
import ListEdgeColoringPfaffianAndBurnsideSystems.LecGame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V R : Type}

/-- Exponents above the threshold on the marked set, fixed elsewhere. -/
def Fits (t : Finset V) (d e : V →₀ ℕ) : Prop :=
  ∀ i, d i ≤ e i ∧ (i ∉ t → e i = d i)

theorem Fits.refl (t : Finset V) (d : V →₀ ℕ) : Fits t d d :=
  fun _ => ⟨le_rfl, fun _ => rfl⟩

theorem Fits.le {t : Finset V} {d e : V →₀ ℕ} (h : Fits t d e) : d ≤ e :=
  fun i => (h i).1

variable [DecidableEq V] {t : Finset V} {d e : V →₀ ℕ} {i : V} {a : ℕ}

theorem fits_split (hi : i ∈ t) (ha : d i = a + 1) :
    Fits t (d.update i a) e ↔ Fits t d e ∨ Fits (t.erase i) (d.update i a) e := by
  constructor
  · intro h
    by_cases hx : e i = a
    · right
      intro j
      refine ⟨(h j).1, fun hj => ?_⟩
      by_cases he : j = i
      · subst j
        simpa [Finsupp.update_apply] using hx
      exact (h j).2 (fun hm => hj (Finset.mem_erase.mpr ⟨he, hm⟩))
    · left
      intro j
      by_cases he : j = i
      · subst j
        have hu := (h i).1
        simp only [Finsupp.update_apply, ↓reduceIte] at hu
        exact ⟨ha ▸ Nat.lt_of_le_of_ne hu (Ne.symm hx), fun hn => (hn hi).elim⟩
      simpa [Finsupp.update_apply, he] using h j
  · rintro (h | h) j
    · by_cases he : j = i
      · subst j
        have hu := (h i).1
        rw [ha] at hu
        exact ⟨by simpa [Finsupp.update_apply] using Nat.le_of_succ_le hu,
          fun hn => (hn hi).elim⟩
      simpa [Finsupp.update_apply, he] using h j
    exact ⟨(h j).1, fun hn => (h j).2 fun hm => hn (Finset.erase_subset i t hm)⟩

theorem fits_disjoint (ha : d i = a + 1)
    (h : Fits t d e) : ¬ Fits (t.erase i) (d.update i a) e := by
  intro h'
  have hx := (h' i).2 (Finset.notMem_erase i t)
  simp only [Finsupp.update_apply, ↓reduceIte] at hx
  have hu := (h i).1
  rw [hx, ha] at hu
  exact Nat.not_succ_le_self a hu

variable [CommSemiring R]

/-- Sum of the coefficients indexed by a translated coordinate cone. -/
noncomputable def mass (P : MvPolynomial V R) (t : Finset V) (d : V →₀ ℕ) : R := by
  classical
  exact ∑ e ∈ P.support, if Fits t d e then P.coeff e else 0

theorem mass_split (P : MvPolynomial V R) (hi : i ∈ t) (ha : d i = a + 1) :
    mass P t (d.update i a) = mass P t d + mass P (t.erase i) (d.update i a) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases h : Fits t d e
  · simp [fits_split hi ha, h, fits_disjoint ha h]
  simp [fits_split hi ha, h]

theorem mass_lower {P : MvPolynomial V R} (hi : i ∈ t) (ha : d i = a + 1)
    (h : mass P t d ≠ 0) :
    mass P t (d.update i a) ≠ 0 ∨ mass P (t.erase i) (d.update i a) ≠ 0 := by
  by_cases h' : mass P (t.erase i) (d.update i a) = 0
  · left
    rwa [mass_split P hi ha, h', add_zero]
  exact Or.inr h'

theorem mass_initial {P : MvPolynomial V R} (hp : P.IsHomogeneous d.degree)
    (t : Finset V) : mass P t d = P.coeff d := by
  classical
  unfold mass
  calc
    _ = ∑ e ∈ P.support, if e = d then P.coeff e else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have h : Fits t d e ↔ e = d := by
        refine ⟨fun h => ?_, fun h => h ▸ Fits.refl t d⟩
        by_contra hne
        have hh := hp (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.degree_eq_weight_one] at hh
        apply (Finsupp.degree_strictMono (lt_of_le_of_ne h.le (Ne.symm hne))).ne
        rw [Finsupp.degree_eq_weight_one]
        exact hh.symm
      simp only [h]
    _ = P.coeff d := by
      rw [Finset.sum_ite_eq']
      by_cases hd : P.coeff d = 0 <;> simp [MvPolynomial.mem_support_iff, hd]

end Lec.Poly
