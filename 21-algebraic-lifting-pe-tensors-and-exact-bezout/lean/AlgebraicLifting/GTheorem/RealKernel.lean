import AlgebraicLifting.GTheorem.RealRows

/-! The kernel of a central Hessian kills every test, even with arbitrary entries outside the chamber. -/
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

abbrev H (p : ChamberPolar B.D) (w z : Row s → ℝ) :=
  p.facetPair (some none) (fun _ => B.h) w z

theorem detect (hJ : J ⊆ Star.slots (n+2)) (hj : j ∈ J) (hk : k ∉ J) (hk0 : k ≠ 0)
    (hw : testMap p J j w = 0) (z : Row s → ℝ) : H p w z = 0 := by
  have hj0 := (slots_mem _).mp (hJ hj)
  have hjk : j ≠ k := fun he => hk (he ▸ hj)
  obtain ⟨σ,h₀,h₁,h₂⟩ := pair_slots hj0 hk0 hjk
  let W : B.Test := ⟨update (Star.central B).val k z,none,B.centre_mem,by
    rw [update_of_ne hk0.symm]; rfl⟩
  let A := update (J.piecewise (fun _ => B.h) W.val) j w
  have he : p.T A = 0 := congrFun hw W
  rw [← p.perm A σ] at he
  refine Eq.trans (congrArg p.T ?_) he
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · rw [h₀,show A 0 = _ from update_of_ne hj0.symm _ _,
      piecewise_eq_of_notMem _ _ _ (slot_zero hJ)]
    change _ = update (Star.central B).val k z 0
    rw [update_of_ne hk0.symm]
    rfl
  refine Fin.cases ?_ (fun a => ?_) l
  · rw [h₁,show A j = _ from update_self ..]
    rfl
  refine Fin.cases ?_ (fun b => ?_) a
  · rw [h₂,show A k = _ from update_of_ne hjk.symm _ _,piecewise_eq_of_notMem _ _ _ hk]
    change _ = update (Star.central B).val k z k
    rw [update_self]
    rfl
  have ha : σ b.succ.succ.succ ≠ j := fun h =>
    Fin.succ_ne_zero _ (Fin.succ_injective _ (σ.injective (h.trans h₁.symm)))
  have hb : σ b.succ.succ.succ ≠ k := fun h =>
    Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ (σ.injective (h.trans h₂.symm))))
  have hc : σ b.succ.succ.succ ≠ 0 := fun h =>
    Fin.succ_ne_zero _ (σ.injective (h.trans h₀.symm))
  rw [show A _ = _ from update_of_ne ha _ _]
  by_cases h : σ b.succ.succ.succ ∈ J
  · rw [piecewise_eq_of_mem _ _ _ h]; rfl
  rw [piecewise_eq_of_notMem _ _ _ h]
  change B.h = update (Star.central B).val k z _
  rw [update_of_ne hb]
  obtain ⟨a',ha'⟩ := Fin.exists_succ_eq_of_ne_zero hc
  rw [← ha']
  rfl

theorem extend_tail (hw : ∀ z, H p w z = 0) (Y : Fin (n+1) → Row s → ℝ) :
    p.T (Fin.cons (atom (some none)) (Fin.cons w Y)) = 0 := by
  let P := fun U : Fin (n+1) → Row s → ℝ =>
    p.T (Fin.cons (atom (some none)) (Fin.cons w U)) = 0
  have step (t : Finset (Fin (n+1))) (U : Fin (n+1) → Row s → ℝ)
      (hU : ∀ i ∉ t, U i ∈ B.D.C) : P U := by
    induction t using Finset.induction_on generalizing U with
    | empty =>
      exact p.propagate_kernel (some none) B.mem hw U (fun i => hU i (notMem_empty _))
    | insert j t _ ih =>
      have h (y) (hy : y ∈ B.D.C) : P (update U j y) := by
        apply ih
        intro i hi
        by_cases he : i = j
        · rwa [he,update_self]
        rw [update_of_ne he]
        exact hU i (by simp [he,hi])
      obtain ⟨y,hy,ha⟩ := Polar.compensate (D := B.D) ⟨B.h,B.mem⟩ (U j)
      have e := p.T.map_update_add (Fin.cons (atom (some none)) (Fin.cons w U)) j.succ.succ (U j) y
      simp only [← Fin.cons_update,update_eq_self] at e
      have e₁ := h _ ha
      have e₂ := h _ hy
      unfold P at e₁ e₂ ⊢
      rw [e₁,e₂,add_zero] at e
      exact e.symm
  exact step univ Y (by simp)

theorem kernel_row (c : Context s o) (hj : j ≠ 0) (hw : ∀ z, H p w z = 0) :
    testMap p {j} j w = 0 := by
  funext W
  obtain ⟨i,hi,he⟩ := W.property
  have hi' : i = none := by
    rcases i with _|i
    · rfl
    rw [c.hull] at hi
    exact (c.out _ i.property hi).elim
  subst i
  let A := update (({j} : Finset _).piecewise (fun _ => B.h) W.val) j w
  let σ := Equiv.swap (Fin.succ 0) j
  let E := fun i => A (σ i)
  have h₀ : E 0 = atom (some none) := by
    have hσ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm hj.symm
    simp [E,A,hσ,hj.symm,he]
  have h₁ : E (Fin.succ 0) = w := by
    simp [E,A,σ]
  have h := extend_tail p hw (Fin.tail (Fin.tail E))
  rw [← h₀,← h₁,show E (Fin.succ 0) = Fin.tail E 0 from rfl,Fin.cons_self_tail,Fin.cons_self_tail] at h
  change p.T A = 0
  rw [← p.perm A σ]
  exact h

end AlgebraicLifting.GTheorem.RealStar
