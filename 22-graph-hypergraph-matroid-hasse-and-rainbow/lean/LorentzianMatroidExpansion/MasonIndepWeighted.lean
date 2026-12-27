module
public import LorentzianMatroidExpansion.MasonIndepDegree
public import LorentzianMatroidExpansion.MasonNewton

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [Fintype I]

theorem supportMass (M : Matroid I) (w : Vec I) (k : ℕ) :
    independentMass (M.restrict {i | w i ≠ 0}) w k = independentMass M w k := by
  classical
  unfold independentMass
  apply sum_congr rfl
  intro s _
  by_cases h : (↑s : Set I) ⊆ {i | w i ≠ 0}
  · simp [Matroid.restrict_indep_iff, h]
  obtain ⟨i,hi,hz⟩ := Set.not_subset.mp h
  have hzero : w i = 0 := by simpa using hz
  simp [prod_eq_zero (show i ∈ s from hi) hzero]

theorem chooseCross (n k m : ℕ) (hn : k+m+2 = n) :
    (k+2)*(m+2)*n.choose k*n.choose (k+2) = (k+1)*(m+1)*n.choose (k+1)^2 := by
  have a := Nat.choose_succ_right_eq n k
  have b := Nat.choose_succ_right_eq n (k+1)
  rw [show n-k = m+2 by omega] at a
  rw [show n-(k+1) = m+1 by omega] at b
  calc
    _ = (n.choose k * (m+2)) * (n.choose (k+2) * (k+2)) := by ring
    _ = _ := by rw [← a, b]; ring

/-- Unit activities on a free matroid realize equality at every interior index. -/
theorem free_mason_equality (I : Type) [Fintype I] (k m : ℕ)
    (hn : k+m+2 = Fintype.card I) :
    let M := Matroid.freeOn (Set.univ : Set I)
    (k+2)*(m+2)*independentCount M k*independentCount M (k+2) =
    (k+1)*(m+1)*independentCount M (k+1)^2 := by
  classical
  have e (a : ℕ) : independentCount (Matroid.freeOn (Set.univ : Set I)) a =
      (Fintype.card I).choose a := by
    simp [independentCount]
  dsimp only
  rw [e, e, e]
  exact chooseCross _ _ _ hn

variable [DecidableEq I]

/-- Only the nonloop parallel classes meeting the support of the activities
count towards the homogenizing degree. -/
def activeClasses (M : Matroid I) (w : Vec I) : ℕ :=
  simpleSize (M.restrict {i | w i ≠ 0})

theorem active_mason (M : Matroid I) {w : Vec I} (hw : ∀ i, 0 ≤ w i)
    (k m : ℕ) (hn : activeClasses M w ≤ k+m+2) :
    (k+2 : ℝ)*(m+2)*independentMass M w k*independentMass M w (k+2) ≤
    (k+1 : ℝ)*(m+1)*independentMass M w (k+1)^2 := by
  have ha : ∀ i, 0 ≤ activity w i := by
    rintro (_|i)
    · exact le_rfl
    exact hw i
  have hp : Lorentzian (m+2+k) (indepTable (M.restrict {i | w i ≠ 0})) := by
    rw [indepTable_degree_iff _ (by omega)]
    unfold activeClasses at hn
    omega
  have h := newton_entries (k := k) (m := m) hp none ha
  simp only [along, count_padded, supportMass] at h
  exact ultra_scale k m h

theorem normalized_mason (M : Matroid I) {w : Vec I} (hw : ∀ i, 0 ≤ w i)
    (n k : ℕ) (hn : activeClasses M w ≤ n) (hk : k+2 ≤ n) :
    (independentMass M w k / n.choose k) *
    (independentMass M w (k+2) / n.choose (k+2)) ≤
    (independentMass M w (k+1) / n.choose (k+1))^2 := by
  let m := n - (k+2)
  have hn' : k+m+2 = n := by unfold m; omega
  have a : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have b : 0 < (n.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have c : 0 < (n.choose (k+2) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := active_mason M hw k m (by omega)
  have e : (k+2 : ℝ)*(m+2)*n.choose k*n.choose (k+2) =
      (k+1 : ℝ)*(m+1)*(n.choose (k+1):ℝ)^2 := by exact_mod_cast chooseCross n k m hn'
  apply le_of_mul_le_mul_left _ (show 0 < (k+2:ℝ)*(m+2) by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (n.choose (k+1):ℝ)),
    congrArg (fun t => t * independentMass M w (k+1)^2) e]

end LorentzianMatroidExpansion
