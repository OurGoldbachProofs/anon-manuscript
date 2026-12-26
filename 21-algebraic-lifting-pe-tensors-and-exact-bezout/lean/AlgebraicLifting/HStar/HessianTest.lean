import AlgebraicLifting.HStar.TestRank
import AlgebraicLifting.HStar.CapGlue
import AlgebraicLifting.LogConcave.PolarRigidity

/-! Two slots left free in a middle degree test recover the Hessian of
every interior facet. -/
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
variable {n : ℕ}

theorem test_set (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ n+1) :
    ∃ I : Finset (Idx (n+2)), I.card = k ∧ 0 ∉ I ∧ Fin.succ 0 ∈ I ∧
      Fin.succ (Fin.succ 0) ∉ I := by
  let a : Idx (n+2) := 0
  let b : Idx (n+2) := Fin.succ 0
  let c : Idx (n+2) := Fin.succ (Fin.succ 0)
  have hba : b ≠ a := Fin.succ_ne_zero _
  have hca : c ≠ a := Fin.succ_ne_zero _
  have hcb : c ≠ b := fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e)
  let S := (((univ : Finset (Idx (n+2))).erase a).erase c).erase b
  have hs : S.card = n := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨hcb.symm,mem_erase.mpr ⟨hba,mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hca,mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨T,ht,hk⟩ := exists_subset_card_eq (show k-1 ≤ S.card by omega)
  have ha : a ∉ T := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp (ht h)).2).2).1 rfl
  have hb : b ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
  have hc : c ∉ T := fun h => (mem_erase.mp (mem_erase.mp (ht h)).2).1 rfl
  refine ⟨insert b T,?_,?_,mem_insert_self _ _,?_⟩
  · rw [card_insert_of_notMem hb,hk,Nat.sub_add_cancel hl]
  · exact fun h => (mem_insert.mp h).elim hba.symm ha
  exact fun h => (mem_insert.mp h).elim hcb hc

variable [DecidableEq α]
variable {v : α → Fin (n+2) → ℝ} {o : α} {B : Cap v o}
variable {I : Finset (Idx (n+2))}

theorem hessian_zero (p : ChamberPolar B.D)
    (hz : 0 ∉ I) (hf : Fin.succ (Fin.succ 0) ∉ I)
    {w : Option α → ℝ} (hw : testMap p I (Fin.succ 0) w = 0)
    (i : α) (hi : v i ∈ interior (convexHull ℝ (Set.range v))) (z : Option α → ℝ) :
    p.T (Fin.cons (Pi.single (some i) 1) (Fin.cons w (Fin.cons z (fun _ => B.h)))) = 0 := by
  let X : Tuple (n+2) α := Fin.cons (atom (some i)) (Fin.cons w (Fin.cons z (fun _ => B.h)))
  let W : B.Test := ⟨X, i, hi, rfl⟩
  have h := congrFun hw W
  change p.T (update (I.piecewise (fun _ => B.h) X) (Fin.succ 0) w) = 0 at h
  suffices update (I.piecewise (fun _ => B.h) X) (Fin.succ 0) w = X by
    rw [this] at h
    exact h
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [update_of_ne (Fin.succ_ne_zero _).symm, piecewise_eq_of_notMem _ _ _ hz]
  refine Fin.cases ?_ (fun l => ?_) l
  · rw [update_self]
    rfl
  rw [update_of_ne (fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e))]
  refine Fin.cases ?_ (fun m => ?_) l
  · rw [piecewise_eq_of_notMem _ _ _ hf]
  simp only [piecewise, X, Fin.cons_succ, ite_self]

end Cap
end AlgebraicLifting.HStar
