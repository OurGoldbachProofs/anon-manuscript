import TwistCompatibility.Genus2.Local.StarAffine

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

local notation "𝔹" => ZMod 2

/-- Six labelled branch points, or five and the pole.
The depth at each pair is measured in the base field. -/
structure RootChart {K : Type} [Field K] (s : Symbols K) where
  pole : Bool
  r : Fin 6 → K
  I : Pairs
  n : Fin 3 → ℕ
  active : ∀ i ∈ I, 0 < n i
  single : pole = true → 2 ∉ I
  distinct : ∀ k j, (pole = true → k ≠ 5) → (pole = true → j ≠ 5) → k ≠ j → r k ≠ r j
  depth : ∀ k j, (pole = true → k ≠ 5) → (pole = true → j ≠ 5) → k ≠ j →
    s.ord (r j - r k) = if pairIndex k ∈ I ∧ pairIndex k = pairIndex j then n (pairIndex k) else 0

namespace RootChart

variable {K : Type} [Field K] {s : Symbols K} (C : RootChart s)

def units : RootData := Matrix.of fun k j =>
  if C.pole = true ∧ k = 5 then 0
  else if C.pole = true ∧ j = 5 then s.sign (-1) else s.sign (C.r j - C.r k)

def leaf (k : Fin 6) : Prop := C.pole = true → k ≠ 5

theorem at_finite {k j : Fin 6} (hk : C.leaf k) (hj : C.leaf j) :
    C.units k j = s.sign (C.r j - C.r k) := by
  have hk' : ¬(C.pole = true ∧ k = 5) := fun h => hk h.1 h.2
  have hj' : ¬(C.pole = true ∧ j = 5) := fun h => hj h.1 h.2
  simp [units,hk',hj']

theorem root_reversed : reversed C.units (s.sign (-1)) := by
  intro i j hij
  by_cases hi : C.leaf i
  · by_cases hj : C.leaf j
    · rw [C.at_finite hi hj,C.at_finite hj hi]
      have h := s.sign_mul (-1) _ (neg_ne_zero.mpr one_ne_zero)
        (sub_ne_zero.mpr (C.distinct i j hi hj hij))
      rw [neg_one_mul,neg_sub] at h
      rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · unfold leaf at hj
      push Not at hj
      simp [units,hj.1,hj.2,hi hj.1]
  · unfold leaf at hi
    push Not at hi
    have hj : j ≠ 5 := fun he => hij (hi.2.trans he.symm)
    simp [units,hi.1,hi.2,hj]

theorem active_leaf {i : Fin 3} (hi : i ∈ C.I) {k : Fin 6} (hk : pairIndex k = i) :
    C.leaf k := by
  intro hp he
  apply C.single hp
  rw [← hk,he] at hi
  exact hi

theorem root_collision (i : Fin 3) (hi : i ∈ C.I) : collision C.units i := by
  intro k hl hr
  by_cases hk : C.leaf k
  · have h₁ := C.active_leaf hi (pair_indices i).1
    have h₂ := C.active_leaf hi (pair_indices i).2
    rw [C.at_finite hk h₁,C.at_finite hk h₂]
    have hne : pairIndex k ≠ pairIndex (left i) := by
      rw [(pair_indices i).1,ne_eq,pair_fiber]
      exact not_or.mpr ⟨hl,hr⟩
    have hh : 0 < s.ord (C.r (left i) - C.r (right i)) := by
      have hx := C.depth _ _ h₂ h₁ (Ne.symm (left_ne_right i))
      rw [hx,(pair_indices i).1,(pair_indices i).2,ite_eq_left ⟨hi,rfl⟩]
      exact_mod_cast C.active i hi
    have hv := C.depth _ _ hk h₁ hl
    rw [ite_eq_right (fun h => hne h.2)] at hv
    have hn := C.distinct _ _ h₁ h₂ (left_ne_right i)
    have hm : C.r (left i) - C.r k ≠ C.r (right i) - C.r k :=
      fun h => hn (sub_left_inj.mp h)
    have ht : s.ord (C.r (left i) - C.r k) <
        s.ord (C.r (left i) - C.r k - (C.r (right i) - C.r k)) := by
      rw [sub_sub_sub_cancel_right,hv]
      exact hh
    exact (s.very_close (sub_ne_zero.mpr (Ne.symm (C.distinct _ _ hk h₁ hl))) hm ht).2.symm
  · unfold leaf at hk
    push Not at hk
    simp [units,hk.1,hk.2]

theorem quintic_units (hp : C.pole = true) : quintic C.units := by
  intro i _
  simp [units,hp]

theorem valuation_label {k j : Fin 6} (hk : C.leaf k) (hj : C.leaf j) (hne : k ≠ j) :
    valuationLabels (depthBits C.I C.n) k j = (s.ord (C.r j - C.r k) : 𝔹) := by
  have h : k = mate j ↔ pairIndex k = pairIndex j := by
    revert hne
    fin_cases k <;> fin_cases j <;> decide
  rw [C.depth k j hk hj hne]
  by_cases he : pairIndex k = pairIndex j
  · by_cases hi : pairIndex j ∈ C.I <;> simp [valuationLabels,h,he,depthBits,hi]
  · simp [valuationLabels,h,he]

theorem chart_rank (t a : 𝔹) :
    updateRank (image C.I C.n C.units t a) (image C.I C.n C.units t (a+1)) =
      if t = 0 then min C.I.card 2 else 4 :=
  classification C.root_reversed C.root_collision C.active t a

end RootChart
end TwistCompatibility.Genus2.Local.Star
