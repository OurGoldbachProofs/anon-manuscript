import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U : Type} {m b r : ℕ}

/-- A transversal chooses one point from each column of a rectangular array. -/
abbrev Transversal (m b : ℕ) := Fin m → Fin b

/-- Save a labelled copy's column indices and every row except the one
in the column of its distinguished vertex. -/
def traceWithout (a : U) (col : Transversal (m + 1) b → U → Fin (m + 1))
    (f : Transversal (m + 1) b) : (U → Fin (m + 1)) × Transversal m b :=
  (col f, fun j => f ((col f a).succAbove j))

theorem traceWithout_fixed (a : U) (col : Transversal (m + 1) b → U → Fin (m + 1))
    {f g : Transversal (m + 1) b} (h : traceWithout a col f = traceWithout a col g) :
    col f = col g ∧ ∀ i, i ≠ col f a → f i = g i := by
  have hc : col f = col g := congrArg Prod.fst h
  refine ⟨hc, ?_⟩
  intro i hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
  have ht : f ((col f a).succAbove j) = g ((col g a).succAbove j) :=
    congrFun (congrArg Prod.snd h) j
  rwa [← hc] at ht

theorem traceWithout_inj (a : U) (col : Transversal (m + 1) b → U → Fin (m + 1))
    {f g : Transversal (m + 1) b} (h : traceWithout a col f = traceWithout a col g)
    (htip : f (col f a) = g (col g a)) : f = g := by
  obtain ⟨hc, he⟩ := traceWithout_fixed a col h
  funext i
  by_cases hi : i = col f a
  · rw [hi]
    rwa [← hc] at htip
  · exact he i hi

/-- Double counting transversals. A trace with more than `r` completions exists
if each column has more than `r` times as many rows as labelled column maps. -/
theorem many_completions [Fintype U] (a : U)
    (col : Transversal (m + 1) b → U → Fin (m + 1))
    (hb : (m + 1) ^ Fintype.card U * r < b) :
    ∃ s : Finset (Transversal (m + 1) b), r < s.card ∧
      ∀ f ∈ s, ∀ g ∈ s, traceWithout a col f = traceWithout a col g := by
  classical
  let t := Finset.univ (α := (U → Fin (m + 1)) × Transversal m b)
  let s := Finset.univ (α := Transversal (m + 1) b)
  have hn : t.card * r < s.card := by
    simp only [t, s, Transversal, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    rw [pow_succ b, mul_comm (b ^ m) b, mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := traceWithout a col) (fun _ _ => Finset.mem_univ _) hn
  exact ⟨_, hc, fun _ hf _ hg => (Finset.mem_filter.mp hf).2.trans
    (Finset.mem_filter.mp hg).2.symm⟩

end Ehb
