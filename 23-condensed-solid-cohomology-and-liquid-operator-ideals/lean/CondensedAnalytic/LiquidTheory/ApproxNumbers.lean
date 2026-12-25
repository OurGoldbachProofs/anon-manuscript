import CondensedAnalytic.LiquidTheory.FiniteAtoms
import CondensedAnalytic.LiquidTheory.SmallMoments

/-! Zero-based approximation numbers. The defining infimum never
assumes existence of a best approximant. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T S : E →L[ℝ] F} {m n : ℕ}

def errors (T : E →L[ℝ] F) (n : ℕ) := {r : ℝ | ∃ A, Low A n ∧ ‖T-A‖ = r}

def an (T : E →L[ℝ] F) (n : ℕ) := sInf (errors T n)

lemma errors_ne (T : E →L[ℝ] F) (n : ℕ) : (errors T n).Nonempty :=
  ⟨_,0,low_zero n,rfl⟩

lemma errors_lb (T : E →L[ℝ] F) (n : ℕ) : 0 ∈ lowerBounds (errors T n) := by
  rintro r ⟨A,_,rfl⟩
  exact norm_nonneg _

lemma an_nonneg (T : E →L[ℝ] F) (n : ℕ) : 0 ≤ an T n :=
  le_csInf (errors_ne T n) fun _ h => errors_lb T n h

lemma an_le (T : E →L[ℝ] F) {A : E →L[ℝ] F} (h : Low A n) : an T n ≤ ‖T-A‖ :=
  csInf_le ⟨0,errors_lb T n⟩ ⟨A,h,rfl⟩

lemma le_an {r : ℝ} (h : ∀ A, Low A n → r ≤ ‖T-A‖) : r ≤ an T n := by
  refine le_csInf (errors_ne T n) ?_
  rintro _ ⟨A,hA,rfl⟩
  exact h A hA

lemma an_approx {r : ℝ} (h : an T n < r) :
    ∃ A, Low A n ∧ ‖T-A‖ < r := by
  obtain ⟨_,⟨A,hA,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (errors_ne T n) h
  exact ⟨A,hA,hr⟩

lemma an_anti (T : E →L[ℝ] F) : Antitone (an T) :=
  fun _ _ h => le_an (fun _ ht => an_le T (ht.mono h))

lemma an_zero (T : E →L[ℝ] F) : an T 0 = ‖T‖ := by
  refine le_antisymm ((an_le T (low_zero 0)).trans (by rw [sub_zero])) (le_an ?_)
  intro A hA
  rw [hA.eq_zero,sub_zero]

lemma an_perturb (T : E →L[ℝ] F) (hS : Low S m) (n : ℕ) :
    an T (m+n) ≤ an (T-S) n := by
  refine le_an fun A hA => ?_
  simpa only [sub_add_eq_sub_sub] using an_le T (hS.add hA)

lemma an_add (S T : E →L[ℝ] F) (m n : ℕ) :
    an (S+T) (m+n) ≤ an S m + an T n := by
  rw [← sub_le_iff_le_add]
  refine le_an fun A ha => ?_
  rw [sub_le_iff_le_add, add_comm ‖S-A‖, ← sub_le_iff_le_add]
  refine le_an fun B hb => ?_
  rw [sub_le_iff_le_add,add_comm ‖T-B‖]
  refine (an_le _ (ha.add hb)).trans ?_
  rw [show S + T - (A+B) = (S-A)+(T-B) by abel]
  exact norm_add_le _ _

lemma le_an_mul {c r : ℝ} (hc : 0 ≤ c) (h : ∀ A, Low A n → r ≤ ‖T-A‖ * c) :
    r ≤ an T n * c := by
  rcases hc.eq_or_lt with e|hc
  · subst c
    simpa using h 0 (low_zero n)
  rw [← div_le_iff₀ hc]
  exact le_an fun A ha => (div_le_iff₀ hc).mpr (h A ha)

lemma Low.pre {U : F →L[ℝ] G} (h : Low U m) (T : E →L[ℝ] F) : Low (U.comp T) m :=
  (LinearMap.rank_comp_le_left T.toLinearMap U.toLinearMap).trans h

lemma Low.post (h : Low T n) (U : F →L[ℝ] G) : Low (U.comp T) n :=
  (LinearMap.rank_comp_le_right T.toLinearMap U.toLinearMap).trans h

theorem an_comp (U : F →L[ℝ] G) (T : E →L[ℝ] F) (m n : ℕ) :
    an (U.comp T) (m+n) ≤ an U m * an T n := by
  apply le_an_mul (an_nonneg T n)
  intro A ha
  rw [mul_comm]
  apply le_an_mul (norm_nonneg _)
  intro B hb
  let W := A.comp T + (U-A).comp B
  have hw : U.comp T - W = (U-A).comp (T-B) := by
    ext x
    simp only [W, ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.add_apply, map_sub]
    abel
  apply (an_le _ ((ha.pre T).add (hb.post (U-A)))).trans
  change ‖U.comp T - W‖ ≤ _
  rw [hw,mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end CondensedAnalytic.LiquidTheory.Approx
