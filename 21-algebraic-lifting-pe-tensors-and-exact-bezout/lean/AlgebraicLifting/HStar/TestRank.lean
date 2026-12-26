import AlgebraicLifting.HStar.Elimination

/-! The degree bound on the rank of the tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open AlgebraicLifting.LogConcave LogConcave.Fan

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {d : ℕ} {α : Type}

namespace Cap
variable {v : α → Fin d → ℝ} {o : α} [Fintype α] [DecidableEq α]
variable {B : Cap v o} {q : U d}

open Module
variable {I : Finset (Idx d)} {j : Idx d}

theorem entry_mem (p : ChamberPolar B.D) (hd : B.downward q) (ht : B.transverse q)
    (hz : 0 ∉ I) (A : Tuple d α) : entry p I A ∈ rowSpace p I q := by
  suffices ∀ s ⊆ I, ∀ (X : Tuple d α) (a : Word d α), (∀ k ∈ I, k ∉ s → X k = atom (a k)) →
      entry p I X ∈ rowSpace p I q by
    exact this I (Subset.refl _) A (fun _ => none) (fun _ h h' => (h' h).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ X a h
    have e : entry p I X = entry p I (atoms a) := by
      funext W
      apply congrArg p.T
      funext k
      by_cases hk : k ∈ I
      · simp [piecewise,hk,h k hk (notMem_empty _),atoms]
      simp [piecewise,hk]
    rw [e]
    exact straighten p hd ht hz a
  | insert r s _ ih =>
    intro hs X a h
    have hr := hs (mem_insert_self _ _)
    have he := entry_expand p hr X (X r)
    rw [update_eq_self] at he
    rw [he]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine ih (fun _ hk => hs (mem_insert_of_mem hk)) _ (update a r i) ?_
    intro k hk hn
    by_cases e : k = r
    · simp [e]
    rw [update_of_ne e, update_of_ne e]
    exact h k hk (by simp [e,hn])

def testMap (p : ChamberPolar B.D) (I : Finset (Idx d)) (j : Idx d) :
    (Option α → ℝ) →ₗ[ℝ] (B.Test → ℝ) :=
  LinearMap.pi fun W => p.T.toLinearMap (I.piecewise (fun _ => B.h) W.val) j

omit [Fintype α] in
theorem testMap_eq (p : ChamberPolar B.D) (hj : j ∈ I) (w : Option α → ℝ) :
    testMap p I j w = entry p I (update (fun _ => B.h) j w) := by
  funext W
  change p.T (update (I.piecewise _ W.val) j w) = p.T _
  apply congrArg p.T
  funext i
  by_cases h : i = j <;> simp [piecewise,h,hj]

theorem rank_bound (p : ChamberPolar B.D) (hd : B.downward q) (ht : B.transverse q)
    (hz : 0 ∉ I) (hj : j ∈ I) :
    finrank ℝ (LinearMap.range (testMap p I j)) ≤ (B.layer q I.card).card := by
  classical
  have h : LinearMap.range (testMap p I j) ≤ rowSpace p I q := by
    rintro _ ⟨w,rfl⟩
    rw [testMap_eq p hj]
    exact entry_mem p hd ht hz _
  let _ := Module.Finite.span_of_finite ℝ (Set.finite_range (standardRow p I q))
  apply le_trans (Submodule.finrank_mono (t := Submodule.span ℝ (Set.range
    (standardRow p I q))) h)
  simpa only [Fintype.card_coe, Set.finrank] using finrank_range_le_card (R := ℝ) (standardRow p I q)

def shift (B : Cap v o) : (V d × ℝ) →ₗ[ℝ] (Option α → ℝ) :=
  LinearMap.pi fun i => match i with
    | none => LinearMap.snd ℝ _ _
    | some j => (B.D.L (some j)).comp (LinearMap.fst ℝ _ _)

theorem layer_rank (p : ChamberPolar B.D) (hd : B.downward q) (ht : B.transverse q)
    (hz : 0 ∉ I) (hj : j ∈ I)
    (hker : ∀ w, testMap p I j w = 0 → ∃ t, ∀ i, B.D.L (some i) t = w (some i)) :
    Fintype.card α ≤ (B.layer q I.card).card + (d+1) := by
  have h : LinearMap.ker (testMap p I j) ≤ LinearMap.range B.shift := by
    intro w hw
    obtain ⟨t,he⟩ := hker w (LinearMap.mem_ker.mp hw)
    refine ⟨(t,w none), ?_⟩
    funext i
    cases i with
    | none => rfl
    | some i => exact he i
  have hh := (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le B.shift)
  have hn := (testMap p I j).finrank_range_add_finrank_ker
  simp only [V, finrank_prod, finrank_self, finrank_pi, Fintype.card_option,
    Fintype.card_fin] at hh hn
  have hr := rank_bound p hd ht hz hj
  omega

end Cap
end AlgebraicLifting.HStar
