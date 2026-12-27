import Mathlib
import EffectiveUnlikelyIntersections.IterationEscape
import EffectiveUnlikelyIntersections.SmallSections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.FiniteHeights

variable {T : Type*}

noncomputable def graphHeight (H : T → ℝ) (u : T → ℕ → ℝ) (n : ℕ) (t : T) : ℝ :=
  H t + u t n

noncomputable def upperHeight (A C s : ℝ) : ℝ :=
  (A+C) / (s-A)

noncomputable def graphCeiling (A C s : ℝ) : ℝ :=
  upperHeight A C s + A*(upperHeight A C s + 1)

theorem control {H q : T → ℝ} {u : T → ℕ → ℝ} {A d : ℝ}
    (hH : ∀ t, 0 ≤ H t) (hu : ∀ t n, 0 ≤ u t n)
    (hd : 1 < d) (step : IterationEscape.StepControl u H d A)
    (limit : IterationEscape.CanonicalLimit u q d) :
    SmallSections.GraphControl H q (graphHeight H u) d A := by
  intro n t
  unfold graphHeight
  refine ⟨le_add_of_nonneg_right (hu t n), ?_⟩
  have h := (abs_le.mp (IterationEscape.comparison hd step limit t n)).2
  linarith only [hH t, h]

theorem graph_upper {H q : T → ℝ} {u : T → ℕ → ℝ} {A d C s : ℝ} {k : ℕ}
    (hd : 1 < d) (hA : 0 ≤ A) (step : IterationEscape.StepControl u H d A)
    (limit : IterationEscape.CanonicalLimit u q d)
    (w : IterationEscape.DegreeWitness u H k s C) (gap : A < s)
    (t : T) (zero : q t = 0) (n : ℕ) :
    graphHeight H u n t ≤ graphCeiling A C s := by
  have h := (abs_le.mp (IterationEscape.comparison hd step limit t n)).1
  rw [zero, mul_zero] at h
  have cut : H t ≤ upperHeight A C s :=
    IterationEscape.height_cut hd step limit w gap t zero
  unfold graphHeight graphCeiling
  exact add_le_add cut (le_trans (by linarith only [h] : u t n ≤ A*(H t+1))
    (mul_le_mul_of_nonneg_left (add_le_add_left cut 1) hA))

def IntegralVectors {m : ℕ} (enc : T → Fin (m+1) → ℤ) (cap : ℤ) : Prop :=
  ∀ t i, enc t i ∈ Finset.Icc (-cap) cap

theorem box_count {m : ℕ} {enc : T → Fin (m+1) → ℤ} {cap : ℤ}
    (integers : IntegralVectors enc cap) (S : Finset T)
    (unique : Set.InjOn enc ↑S) :
    S.card ≤ (Finset.Icc (-cap) cap).card^(m+1) := by
  classical
  let B := Finset.Icc (-cap) cap
  let f := fun t (i : Fin (m+1)) => (⟨enc t i, integers t i⟩ : ↥B)
  have h : Set.InjOn f ↑S := by
    intro a ha b hb hab
    apply unique ha hb
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  have bound := Finset.card_le_card_of_injOn (t := Finset.univ) f
    (fun _ _ => Finset.mem_univ _) h
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] using bound

theorem truncation_error {a b u v : ℝ} (h : |a-b| ≤ u)
    (k : |b| ≤ v) : |a| ≤ u+v := by
  rw [← sub_add_cancel a b]
  exact (abs_add_le _ _).trans (add_le_add h k)

end EffectiveUnlikelyIntersections.FiniteHeights

#print axioms EffectiveUnlikelyIntersections.FiniteHeights.control
#print axioms EffectiveUnlikelyIntersections.FiniteHeights.graph_upper
#print axioms EffectiveUnlikelyIntersections.FiniteHeights.box_count
#print axioms EffectiveUnlikelyIntersections.FiniteHeights.truncation_error
