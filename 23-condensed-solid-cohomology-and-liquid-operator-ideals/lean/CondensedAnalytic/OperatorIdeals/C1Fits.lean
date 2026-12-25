import CondensedAnalytic.OperatorIdeals.C1SelectGoal

noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.LiquidTheory.Spectrum Finset
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T S : E →L[ℝ] G} {L M : ℝ}

def Fits (T : E →L[ℝ] G) (L : ℝ) :=
  ∃ (θ : ℕ → E →L[ℝ] ℝ) (z : ℕ → G), HasSum (atoms θ z) T ∧
    Moment (size θ z) (1/3) ∧ ∑' i, size θ z i ^ ((1:ℝ)/3) ≤ L

lemma Fits.mono (h : Fits T L) (e : L ≤ M) : Fits T M := by
  obtain ⟨θ,z,h₁,h₂,h₃⟩ := h
  exact ⟨θ,z,h₁,h₂,h₃.trans e⟩

lemma Fits.add (h : Fits T L) (k : Fits S M) : Fits (T+S) (L+M) := by
  obtain ⟨θ,z,h₁,h₂,h₃⟩ := h
  obtain ⟨φ,v,k₁,k₂,k₃⟩ := k
  obtain ⟨ha,hb⟩ := combine (HasSum.sum h₁ k₁) h₂ k₂
  exact ⟨_,_,ha,hb.summable,hb.tsum_eq.trans_le (add_le_add h₃ k₃)⟩

lemma Fits.atom (φ : E →L[ℝ] ℝ) (v : G) :
    Fits (φ.smulRight v) (root (‖φ‖*‖v‖)) := by
  let f (i : ℕ) := if i = 0 then φ else 0
  have h : HasSum (atoms f (fun _ => v)) (φ.smulRight v) := by
    refine (hasSum_ite_eq (0:ℕ) (φ.smulRight v)).congr_fun fun i => ?_
    by_cases hi : i = 0 <;> ext <;> simp [hi,f,atoms]
  have hd : HasSum (fun i => size f (fun _ => v) i ^ ((1:ℝ)/3)) (root (‖φ‖*‖v‖)) := by
    refine (hasSum_ite_eq (0:ℕ) (root (‖φ‖*‖v‖))).congr_fun fun i => ?_
    by_cases hi : i = 0 <;> simp [hi,f,size,root,Real.zero_rpow]
  exact ⟨_,_,h,hd.summable,hd.tsum_eq.le⟩

lemma Fits.zero : Fits (0 : E →L[ℝ] G) 0 := by
  have h := Fits.atom (0 : E →L[ℝ] ℝ) (0 : G)
  simpa using h

lemma Fits.sum {I : Type} (s : Finset I) (A : I → E →L[ℝ] G) (b : I → ℝ)
    (h : ∀ i ∈ s, Fits (A i) (b i)) : Fits (∑ i ∈ s, A i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Fits.zero (E := E) (G := G))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end CondensedAnalytic.OperatorIdeals.C1
