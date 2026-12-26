import TwistCompatibility.Elliptic.Dyadic.RankMasks
import TwistCompatibility.Elliptic.Instances.NewPlace
import TwistCompatibility.Elliptic.Mixed.Examples

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic
open Descent
open Module
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def E₂ : Curve := ⟨2,1,[]⟩
def E₄ : Curve := ⟨4,2,[]⟩
def E₁₈ : Curve := ⟨18,1,[3,17]⟩
def E₂₀ : Curve := ⟨20,25,[5]⟩

def witnesses := [E₂,E₄,Mixed.Gaussian.full,E₂₀,E₁₈]

theorem odd_places : ∀ c ∈ witnesses,
    c.ps.toFinset = (c.H.natAbs.primeFactors ∪ c.K.natAbs.primeFactors ∪
      (c.H-c.K).natAbs.primeFactors).erase 2 := by
  decide +kernel

theorem separated_places : Mixed.Gaussian.full.ps = [3] ∧ E₂₀.ps = [5] ∧
    Disjoint Mixed.Gaussian.full.ps.toFinset E₂₀.ps.toFinset := by
  simp [Mixed.Gaussian.full,E₂₀]

/-- Both positive models give exactly the same four dyadic spaces and the
same two real lines. The other three models have their own profiles. -/
theorem actual_profiles :
    Descent.labels.all (fun l => matchAt ⟨E₂,0,0⟩ l && matchAt ⟨E₁₈,0,0⟩ l &&
      matchAt ⟨E₄,56,0⟩ l && matchAt ⟨Mixed.Gaussian.full,3,0⟩ l &&
      matchAt ⟨E₂₀,13,0⟩ l) = true ∧
    ∀ l ∈ Descent.labels, actualCodes E₂ l = actualCodes E₁₈ l := by
  decide +kernel

theorem actual_rows : Descent.labels.map (fun l => score E₂ l 0) = [2,0,1,1,1,1,0,2] ∧
    Descent.labels.map (fun l => score E₄ l 0) = [2,1,0,1,1,0,1,2] := by
  decide +kernel

theorem witness_checks :
    witnesses.all (fun c => valid c && Descent.labels.all (fun l =>
      (choices c).all (forcedCheck c l))) = true := by
  decide +kernel

theorem checked {c : Curve} (hc : c ∈ witnesses) : valid c = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp witness_checks _ hc)).1

/-- Equality of the old nullity and the nullity after the two fresh
equations, for every unit twist of any one of the five witnesses. -/
theorem fresh_score {c : Curve} (hc : c ∈ witnesses)
    {d : ℤ} (hd : unitInput c d) :
    finrank F (newKernel c d) = score c (actualLabel d) (word d c.ps) := by
  let l := actualLabel d
  let z := word d c.ps
  have hf := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp witness_checks _ hc)).2
  have he : forcedCheck c l z = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hf l (label_mem d)) z (word_mem _ _)
  simp only [forcedCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  have low : correctedKernel c l z ≤ newKernel c d := by
    intro v hv
    rw [correctedKernel,rows_zero] at hv
    constructor
    · change v ∈ solutions c l z
      rw [solutions,rows_zero]
      exact fun x hx => hv x (List.mem_append.mpr (Or.inr hx))
    · apply LinearMap.mem_ker.mpr
      funext i
      apply hv (unitRow c d.natAbs i)
      apply List.mem_append.mpr
      left
      simp only [unitRow,correctedRows,symbolRows,corrected_word hd,l,z]
      split <;> simp
  have h := Submodule.finrank_mono low
  rw [correctedKernel,← Genus2.Curves.nullity_eq _ _ he.1,he.2] at h
  refine le_antisymm ?_ h
  rw [score_eq (checked hc) (label_mem d) (word_mem _ _)]
  exact Submodule.finrank_mono inf_le_left

def comparisons : List (Curve × Curve × Nat) :=
  [(E₂,E₂,9),(E₂,E₁₈,15),(E₂,E₄,14),(Mixed.Gaussian.full,E₂₀,14)]

theorem prescribed : ∀ c ∈ comparisons, pattern (curveMasks c.1) (curveMasks c.2.1) = c.2.2 := by
  decide +kernel

theorem members : ∀ c ∈ comparisons, c.1 ∈ witnesses ∧ c.2.1 ∈ witnesses := by
  simp [comparisons,witnesses]

def samples : List ℤ := [7,11,13,29,83]

theorem sample_units : ∀ d ∈ samples, 0 < d ∧ d.natAbs.Prime ∧ ∀ c ∈ witnesses, unitInput c d := by
  unfold unitInput
  decide +kernel

theorem sample_hits : ∀ c ∈ comparisons, ∀ r s : Fin 2, c.2.2.testBit (2*r.val+s.val) = true →
    ∃ d ∈ samples, score c.1 (actualLabel d) (word d c.1.ps) = r.val ∧
      score c.2.1 (actualLabel d) (word d c.2.1.ps) = s.val := by
  norm_num [comparisons,samples,E₂,E₄,E₁₈,Mixed.Gaussian.full,E₂₀,word,symbolDigit]
  repeat' apply And.intro
  all_goals decide +kernel

/-- Exact patterns for signed fresh primes, with a positive prime
witness in the displayed sample for every accepted bit. -/
theorem fresh_patterns {c : Curve × Curve × Nat} (hc : c ∈ comparisons) (r s : Fin 2) :
    c.2.2.testBit (2*r.val+s.val) = true ↔
      ∃ d : ℤ, d.natAbs.Prime ∧ unitInput c.1 d ∧ unitInput c.2.1 d ∧
        finrank F (newKernel c.1 d) = r.val ∧ finrank F (newKernel c.2.1 d) = s.val := by
  obtain ⟨ha,hb⟩ := members c hc
  constructor
  · intro h
    obtain ⟨d,hd,h₁,h₂⟩ := sample_hits c hc r s h
    obtain ⟨_,hp,hu⟩ := sample_units d hd
    exact ⟨d,hp,hu _ ha,hu _ hb,(fresh_score ha (hu _ ha)).trans h₁,
      (fresh_score hb (hu _ hb)).trans h₂⟩
  · rintro ⟨d,_,hua,hub,h₁,h₂⟩
    rw [← prescribed c hc,exact_pattern (checked ha) (checked hb)]
    rw [fresh_score ha hua,score_eq (checked ha) (label_mem d) (word_mem _ _)] at h₁
    rw [fresh_score hb hub,score_eq (checked hb) (label_mem d) (word_mem _ _)] at h₂
    exact ⟨⟨_,List.mem_range.mp (label_mem d)⟩,⟨_,word_mem _ _,h₁⟩,⟨_,word_mem _ _,h₂⟩⟩

end TwistCompatibility.Elliptic.Dyadic
