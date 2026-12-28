import ErdosHajnalBlockadesAndSixVertexSystems.EhbCFlags
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {n m x y i j p : ℕ}

theorem bitAt_eq (x i : ℕ) : bitAt x i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp [bitAt]

theorem link_diag (x i : ℕ) : link x i i = false := by simp [link]

theorem link_asc (x : ℕ) (h : i < j) : link x i j = x.testBit (start j + i) := by
  simp [link, h.ne, h, bitAt_eq]

theorem link_symm (x i j : ℕ) : link x i j = link x j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [link, h.ne, h.ne', h, Nat.not_lt.mpr h.le]
  · rw [h]
  · simp [link, h.ne, h.ne', h, Nat.not_lt.mpr h.le]

def graph (n x : ℕ) : SimpleGraph (Fin n) where
  Adj i j := link x i j
  symm := ⟨fun _ _ h => (link_symm _ _ _).trans h⟩
  loopless := ⟨fun i => by simp [link_diag]⟩

def Same {V U : Type} (G : SimpleGraph V) (H : SimpleGraph U) : Prop :=
  Nonempty (SimpleGraph.Iso G H)

theorem map_pass (h : matchMap n m x y p = true) (i : Fin n) :
    digit p i < m ∧ ∀ j, j < i.val → digit p i ≠ digit p j ∧
      link x i j = link y (digit p i) (digit p j) := by
  have a := every_iff.mp h i i.isLt
  simpa only [Bool.and_eq_true, decide_eq_true_eq, every_iff, bne_iff_ne, beq_iff_eq] using a

theorem map_injection (h : matchMap n m x y p = true) :
    Nonempty (SimpleGraph.Embedding (graph n x) (graph m y)) := by
  let f : Fin n → Fin m := fun i => ⟨digit p i, (map_pass h i).1⟩
  have step (i j : Fin n) (lt : j < i) :
      f i ≠ f j ∧ link x i j = link y (f i) (f j) := by
    have b := (map_pass h i).2 _ lt
    exact ⟨fun e => b.1 (congrArg Fin.val e), b.2⟩
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with a|a|a
    · exact ((step _ _ a).1 e.symm).elim
    · exact a
    · exact ((step _ _ a).1 e).elim
  refine ⟨⟨⟨f, inj⟩, ?_⟩⟩
  intro i j
  change link y (f i) (f j) = true ↔ link x i j = true
  rcases lt_trichotomy i j with a|a|a
  · rw [link_symm y, link_symm x, (step _ _ a).2]
  · rw [a, link_diag, link_diag]
  · rw [(step _ _ a).2]

theorem match_iso (h : matchMap n n x y p = true) : Same (graph n x) (graph n y) := by
  obtain ⟨e⟩ := map_injection h
  exact ⟨⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, rfl⟩), e.map_rel_iff⟩⟩

end Ehb
