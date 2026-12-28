import VizingCartesianDominationSystems.VcdGapOne
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {n : ℕ}

theorem cycle_diff (x y : Fin n) : (x-y).val =
    if y.val ≤ x.val then x.val - y.val else n - y.val + x.val := by
  split
  · exact Fin.sub_val_of_le (by omega)
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]

theorem cycle_step {x y : Fin n} (hn : Near (SimpleGraph.cycleGraph n) x y) :
    x.val = y.val ∨ x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val + 1 = n ∧ y.val = 0) ∨ (y.val + 1 = n ∧ x.val = 0) := by
  rcases hn with e|e
  · exact Or.inl (congrArg Fin.val e)
  rw [SimpleGraph.cycleGraph_adj', cycle_diff, cycle_diff] at e
  split_ifs at e <;> omega

theorem cycle_close {x y : Fin n}
    (h : x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1) :
    Near (SimpleGraph.cycleGraph n) x y := by
  by_cases he : x = y
  · exact Or.inl he
  right
  rw [SimpleGraph.cycleGraph_adj', cycle_diff, cycle_diff]
  have := mt Fin.ext he
  split_ifs <;> omega

theorem cycle_upper (n : ℕ) : gamma (SimpleGraph.cycleGraph n) ≤ (n+2) / 3 := by
  let f : Fin ((n+2)/3) → Fin n := fun i => ⟨min (3*i.val+1) (n-1),by omega⟩
  let T := Finset.univ.image f
  have h : Dominates (SimpleGraph.cycleGraph n) T := by
    intro x
    let i : Fin ((n+2)/3) := ⟨x.val/3,by omega⟩
    refine ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ _), cycle_close ?_⟩
    simp only [f,i]
    omega
  exact (gamma_le _ h).trans (Finset.card_image_le.trans (by simp))

theorem cycle_pack (n : ℕ) : n / 3 ≤ rho (SimpleGraph.cycleGraph n) := by
  let f : Fin (n / 3) → Fin n := fun i => ⟨3*i.val+1,by omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have e := congrArg Fin.val he
    simp only [f] at e
    omega
  let T := Finset.univ.image f
  have hp : Pack (SimpleGraph.cycleGraph n) T := by
    intro x
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha,he⟩ := selected.mp ha
    obtain ⟨hb,hd⟩ := selected.mp hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    have hi := cycle_step he
    have hj := cycle_step hd
    simp only [f] at hi hj
    exact congrArg f (by omega)
  have h := pack_le _ hp
  simpa [T,Finset.card_image_of_injective _ hf] using h

theorem cycles (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Sharp (SimpleGraph.cycleGraph n) H :=
  plus_one (by have := cycle_upper n; have := cycle_pack n; omega) H

end VizingCartesianDominationSystems
