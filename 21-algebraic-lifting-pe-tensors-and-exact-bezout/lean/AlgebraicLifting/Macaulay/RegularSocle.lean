import AlgebraicLifting.Macaulay.RegularTranslation

/-! Exchanging one homogeneous equation for a coordinate, and descending from saturation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Finset
open Resultants (adjoinOne old_mem new_mem mem_adjoinOne cancel_exchange cancel_swap
  cancellable cancellable_pow stable stable_bot stable_adjoin translate_cancel)

variable {n : ℕ}

variable {R : Type*} [CommRing R] {I : Ideal (Form n R)} {f : Form n R}

def gradedIdeal (I : Ideal (Form n R)) : Prop := ∀ p ∈ I, ∀ m, clip m 0 p ∈ I

theorem graded_bot : gradedIdeal (⊥ : Ideal (Form n R)) := by
  intro p hp m
  rw [Ideal.mem_bot] at hp
  simp [hp,clip]

theorem graded_adjoinOne {a : ℕ} (hI : gradedIdeal I) (hf : f.IsHomogeneous a) :
    gradedIdeal (adjoinOne I f) := by
  intro p hp m
  obtain ⟨q,hq⟩ := mem_adjoinOne.mp hp
  apply mem_adjoinOne.mpr
  refine ⟨clip m a q, ?_⟩
  have hh := hI _ hq m
  rw [sub_eq_add_neg,← mul_neg,clip_add,clip_mul hf,zero_add] at hh
  have hneg : clip m a (-q) = -clip m a q := by
    unfold clip
    split_ifs <;> simp
  rwa [hneg,mul_neg,← sub_eq_add_neg] at hh

/-- No socle in degree m. -/
def noSocle (I : Ideal (Form n R)) (m : ℕ) : Prop :=
  ∀ p : Form n R, p.IsHomogeneous m → (∀ i, X i * p ∈ I) → p ∈ I

theorem noSocle_step {x : Fin n} {a m : ℕ} (hI : gradedIdeal I)
    (hh : f.IsHomogeneous a) (hx : cancellable I (X x)) (hf : cancellable I f)
    (hs : noSocle (adjoinOne I (X x)) (1+m-a)) : noSocle (adjoinOne I f) m := by
  intro p hp hm
  obtain ⟨u,hu⟩ := mem_adjoinOne.mp (hm x)
  let q := clip (1+m) a u
  have he : X x*p - f*q ∈ I := by
    have eq := hI _ hu (1+m)
    rw [sub_eq_add_neg,← mul_neg,clip_add,clip_hom ((isHomogeneous_X _ _).mul hp),
      ite_eq_left (add_zero _),clip_mul hh,zero_add] at eq
    have hneg : clip (1+m) a (-u) = -q := by
      unfold q clip
      split_ifs <;> simp
    rwa [hneg,mul_neg,← sub_eq_add_neg] at eq
  apply cancel_exchange hx he
  apply hs
  · unfold q clip
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    exact isHomogeneous_zero _ _ _
  intro i
  obtain ⟨v,hv⟩ := mem_adjoinOne.mp (hm i)
  apply mem_adjoinOne.mpr
  refine ⟨v,hf _ ?_⟩
  rw [show f*(X i*q-X x*v) = X x*(X i*p-f*v) - X i*(X x*p-f*q) by ring]
  exact I.sub_mem (I.mul_mem_left _ hv) (I.mul_mem_left _ he)

theorem saturation_descent (I : Ideal (Form n R)) {D : ℕ} (hs : ∀ m ≥ D, noSocle I m)
    (k : Fin n → ℕ) {m : ℕ} {p : Form n R} (hp : p.IsHomogeneous m)
    (hn : D ≤ m) (hm : ∀ i, X i ^ k i * p ∈ I) : p ∈ I := by
  by_cases h : ∃ i, k i = 0
  · obtain ⟨i,hi⟩ := h
    simpa [hi] using hm i
  push Not at h
  apply hs m hn p hp
  intro j
  let l := fun i => if i = j then k i - 1 else k i
  refine saturation_descent I hs l ((isHomogeneous_X R _).mul hp) (by omega) ?_
  intro i
  by_cases e : i = j
  · subst i
    rw [show l j = k j - 1 by simp [l], ← mul_assoc, ← pow_succ,Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (h j))]
    exact hm j
  rw [show l i = k i from ite_eq_right e,mul_left_comm]
  exact I.mul_mem_left _ (hm i)
termination_by ∑ i, k i
decreasing_by
  apply sum_lt_sum
  · intro i _
    split_ifs <;> omega
  refine ⟨j,mem_univ _,?_⟩
  simp only [↓reduceIte]
  have hj : k j ≠ 0 := fun e => h ⟨j,e⟩
  omega


end AlgebraicLifting.Macaulay
