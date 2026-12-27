import TotalColoringConjecture.TccConformable
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {m n : ℕ}

theorem residueCancel {a b x : ℕ} (h : (x+a)%n = (x+b)%n) (ha : a < n) (hb : b < n) :
    a = b :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) h) ha hb

theorem cyclicClique (h : n ≤ m) (o : Odd m) :
    Total (⊤ : SimpleGraph (Fin n)) m := by
  have g : m.gcd 2 = 1 := (Nat.coprime_two_left.mpr o).symm
  have p : 0 < m := o.pos
  refine ⟨fun x => (x.val+x.val)%m,fun x y => (x.val+y.val)%m,
    ⟨?_,?_,?_,?_⟩,fun _ => Nat.mod_lt _ p,fun _ => Nat.mod_lt _ p⟩
  · intro x y _
    rw [add_comm]
  · intro x y q e
    rw [← two_mul,← two_mul] at e
    exact q.ne (Fin.ext ((Nat.ModEq.cancel_left_of_coprime g e).eq_of_lt_of_lt
      (x.isLt.trans_le h) (y.isLt.trans_le h)))
  · intro x y q e
    exact q.ne (Fin.ext (residueCancel e (x.isLt.trans_le h) (y.isLt.trans_le h)))
  intro x y z _ _ e
  exact Fin.ext (residueCancel e (y.isLt.trans_le h) (z.isLt.trans_le h))

theorem evenCliqueBarrier (hn : 0 < n) (he : n%2 = 0) :
    ¬ Conformable (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨v,h,p,t⟩
  let x : Fin n := ⟨0,hn⟩
  have f : frequency v (v x) = 1 := by
    have a : (Finset.univ.filter fun z => v z = v x) = {x} := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun q => Classical.byContradiction fun r => p ((SimpleGraph.top_adj _ _).mpr r) q,
        fun q => congrArg v q⟩
    rw [frequency,a,Finset.card_singleton]
  have d : ∀ y : Fin n, (⊤ : SimpleGraph (Fin n)).degree y =
      (⊤ : SimpleGraph (Fin n)).maxDegree := fun y => by
    rw [SimpleGraph.maxDegree_top]
    exact SimpleGraph.IsRegularOfDegree.top.degree_eq y
  have z : (Finset.range ((⊤ : SimpleGraph (Fin n)).maxDegree + 1) |>.filter
      fun a => frequency v a % 2 ≠ Fintype.card (Fin n) % 2).Nonempty :=
    ⟨v x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h x),by simp [f,he]⟩⟩
  simp only [d,Nat.sub_self,Finset.sum_const_zero] at t
  exact (Nat.not_lt_of_le t) (Finset.card_pos.mpr z)

theorem cliqueOdd (h : Odd n) : Exact (⊤ : SimpleGraph (Fin n)) n := by
  refine ⟨cyclicClique le_rfl h,fun k t => ?_⟩
  have p := h.pos
  have q := t.star ⟨0,p⟩
  rw [SimpleGraph.IsRegularOfDegree.top.degree_eq,Fintype.card_fin] at q
  omega

theorem cliqueEven (h : 0 < n) (a : n%2 = 0) :
    Exact (⊤ : SimpleGraph (Fin n)) (n+1) := by
  let : NeZero n := ⟨h.ne'⟩
  refine ⟨cyclicClique (by omega) (by exact ⟨n/2,by omega⟩),fun k t => ?_⟩
  have q := nonconformable (evenCliqueBarrier h a) t
  rw [SimpleGraph.maxDegree_top,Fintype.card_fin] at q
  omega

end TotalColoringConjecture
