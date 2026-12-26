import AlgebraicLifting.PolytopeEuler.Lefschetz

/-! Representing degree one by support vectors and recovering the central facet Hessian from any two distinct slots. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.RealStar
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {n : ℕ} {s : Finset (Fin (n+2) → ℝ)} {o : Fin (n+2) → ℝ} {B : TopFan s o}
  {q : U (n+2)} {I J : Finset (Idx (n+2))} {j k : Idx (n+2)}
  {w z : Row s → ℝ} (p : ChamberPolar B.D)

theorem image_singleton (j : Idx (n+2)) (q : U (n+2)) :
    rowSpace p {j} q ≤ LinearMap.range (testMap p {j} j) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  unfold standardRow
  generalize atoms (α := Index s) (d := n+2) _ = A
  refine ⟨A j,?_⟩
  funext W
  change p.T (update (({j} : Finset _).piecewise (fun _ => B.h) W.val) j (A j)) = p.T _
  apply congrArg p.T
  funext i
  by_cases hi : i = j <;> simp [hi,Finset.piecewise]

theorem image_eval (h : ({j} : Finset _) ⊆ J) (hJ : J ⊆ Star.slots (n+2))
    (w : Row s → ℝ) :
    evaluate B hJ (testMap p {j} j w) = testMap p J j w := by
  rw [testMap_eq p (mem_singleton_self _),testMap_eq p (h (mem_singleton_self _)),
    evaluate_entry p h hJ]
  congr 1
  funext i
  by_cases hi : i = j <;> simp [hi,Finset.piecewise]

theorem test_central (hJ : J ⊆ Star.slots (n+2)) (hj : j ∈ J) (w : Row s → ℝ) :
    testMap p J j w (Star.central B) =
    p.facetPair (some none) (fun _ => B.h) w B.h := by
  let σ := Equiv.swap (Fin.succ 0) j
  let A := update (J.piecewise (fun _ => B.h) (Star.central B).val) j w
  have hj0 : j ≠ 0 := (slots_mem _).mp (hJ hj)
  change p.T A = _
  rw [← p.perm A σ,ChamberPolar.facetPair]
  apply congrArg p.T
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · have he : σ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm hj0.symm
    rw [he,show A 0 = _ from update_of_ne hj0.symm _ _,
      piecewise_eq_of_notMem _ _ _ (slot_zero hJ)]
    rfl
  refine Fin.cases ?_ (fun a => ?_) l
  · rw [show σ (Fin.succ 0) = j from Equiv.swap_apply_left _ _,show A j = _ from update_self ..]
    rfl
  have he : σ a.succ.succ ≠ j := fun hh =>
    Fin.succ_ne_zero a (Fin.succ_injective _
      (σ.injective (hh.trans (Equiv.swap_apply_left _ _).symm)))
  have hz : σ a.succ.succ ≠ 0 := by
    have h' : σ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm hj0.symm
    exact fun hh => Fin.succ_ne_zero _ (σ.injective (hh.trans h'.symm))
  rw [show A _ = _ from update_of_ne he _ _]
  obtain ⟨b,hb⟩ := Fin.exists_succ_eq_of_ne_zero hz
  rw [← hb]
  delta Star.central
  simp [piecewise]
  exact Fin.cases rfl (fun _ => rfl) a

theorem pair_slots (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm (Idx (n+2)), σ 0 = 0 ∧ σ (Fin.succ 0) = j ∧
      σ (Fin.succ (Fin.succ 0)) = k := by
  let τ := Equiv.swap (Fin.succ 0) j
  let b : Idx (n+2) := Fin.succ (Fin.succ 0)
  have h₀ : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm hj.symm
  have h₁ : τ (Fin.succ 0) = j := Equiv.swap_apply_left _ _
  have hb : τ b ≠ 0 := fun he => Fin.succ_ne_zero _ (τ.injective (he.trans h₀.symm))
  have hc : τ b ≠ j := fun he =>
    Fin.succ_ne_zero _ (Fin.succ_injective _ (τ.injective (he.trans h₁.symm)))
  exact ⟨τ.trans (Equiv.swap (τ b) k),by
    rw [Equiv.trans_apply,h₀,Equiv.swap_apply_of_ne_of_ne hb.symm hk.symm],by
    rw [Equiv.trans_apply,h₁,Equiv.swap_apply_of_ne_of_ne hc.symm hjk],
    Equiv.swap_apply_left _ _⟩

end AlgebraicLifting.GTheorem.RealStar
