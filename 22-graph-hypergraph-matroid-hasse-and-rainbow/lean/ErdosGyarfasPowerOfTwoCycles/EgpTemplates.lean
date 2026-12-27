import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {α : Type*} [DecidableEq α] {S : Set (Equiv.Perm α)}

theorem starSwaps {a b c d : α} (h : [a,b,c,d].Nodup)
    (h0 : Equiv.swap a b ∈ S) (h1 : Equiv.swap a c ∈ S) (h2 : Equiv.swap a d ∈ S) :
    HasCycle (SimpleGraph.mulCayley S) 8 := by
  let f : Fin 4 → α := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro x y e
    simp at h
    fin_cases x <;> fin_cases y <;> first | rfl | (simp [f] at e; grind)
  let ι : Fin 4 ↪ α := ⟨f,hf⟩
  let T : Finset (Equiv.Perm (Fin 4)) := {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3}
  refine cayForward (Equiv.Perm.viaEmbeddingHom ι) (Equiv.Perm.viaEmbeddingHom_injective ι)
    (S := (T : Set _)) ?_ ?_
  · intro x hx
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [embeddedSwap]
      exact h0
    · rw [embeddedSwap]
      exact h1
    · rw [embeddedSwap]
      exact h2
  · let u : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let v : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    let w : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    exact cycleFromList 1 [u, u * v, u * v * u, u * v * u * w, u * v * u * w * u, u * v * u * w * u * v, u * v * u * w * u * v * u] rfl (by decide)
      (by decide +kernel) (by decide +kernel)

theorem triSwaps {a b c : α} (h : [a,b,c].Nodup)
    (h0 : Equiv.swap a b ∈ S) (h1 : Equiv.swap a c ∈ S) (h2 : Equiv.swap b c ∈ S) :
    HasCycle (SimpleGraph.mulCayley S) 4 := by
  let f : Fin 3 → α := ![a,b,c]
  have hf : Function.Injective f := by
    intro x y e
    simp at h
    fin_cases x <;> fin_cases y <;> first | rfl | (simp [f] at e; grind)
  let ι : Fin 3 ↪ α := ⟨f,hf⟩
  let T : Finset (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
  refine cayForward (Equiv.Perm.viaEmbeddingHom ι) (Equiv.Perm.viaEmbeddingHom_injective ι)
    (S := (T : Set _)) ?_ ?_
  · intro x hx
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [embeddedSwap]
      exact h0
    · rw [embeddedSwap]
      exact h1
    · rw [embeddedSwap]
      exact h2
  · let u : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let v : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let w : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    exact cycleFromList 1 [u, u * v, u * v * u] rfl (by decide)
      (by decide +kernel) (by decide +kernel)

theorem mixedTwo {a b c : α} (h : [a,b,c].Nodup)
    (h0 : Equiv.swap a b ∈ S) (h1 : turn a b c ∈ S) :
    HasCycle (SimpleGraph.mulCayley S) 4 := by
  let f : Fin 3 → α := ![a,b,c]
  have hf : Function.Injective f := by
    intro x y e
    simp at h
    fin_cases x <;> fin_cases y <;> first | rfl | (simp [f] at e; grind)
  let ι : Fin 3 ↪ α := ⟨f,hf⟩
  let T : Finset (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1, turn 0 1 2}
  refine cayForward (Equiv.Perm.viaEmbeddingHom ι) (Equiv.Perm.viaEmbeddingHom_injective ι)
    (S := (T : Set _)) ?_ ?_
  · intro x hx
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [embeddedSwap]
      exact h0
    · rw [embeddedTurn]
      exact h1
  · let u : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let v : Equiv.Perm (Fin 3) := turn 0 1 2
    exact cycleFromList 1 [u, u * v, u * v * u] rfl (by decide)
      (by decide +kernel) (by decide +kernel)

theorem mixedOne {a b c d : α} (h : [a,b,c,d].Nodup)
    (h0 : Equiv.swap a d ∈ S) (h1 : turn a b c ∈ S) :
    HasCycle (SimpleGraph.mulCayley S) 8 := by
  let f : Fin 4 → α := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro x y e
    simp at h
    fin_cases x <;> fin_cases y <;> first | rfl | (simp [f] at e; grind)
  let ι : Fin 4 ↪ α := ⟨f,hf⟩
  let T : Finset (Equiv.Perm (Fin 4)) := {Equiv.swap 0 3, turn 0 1 2}
  refine cayForward (Equiv.Perm.viaEmbeddingHom ι) (Equiv.Perm.viaEmbeddingHom_injective ι)
    (S := (T : Set _)) ?_ ?_
  · intro x hx
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [embeddedSwap]
      exact h0
    · rw [embeddedTurn]
      exact h1
  · let u : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    let v : Equiv.Perm (Fin 4) := turn 0 1 2
    exact cycleFromList 1 [u, u * v, u * v * u, u * v * u * v, u * v * u * v * u, u * v * u * v * u * v, u * v * u * v * u * v * u] rfl (by decide)
      (by decide +kernel) (by decide +kernel)

theorem turnsOne {a b c d e : α} (h : [a,b,c,d,e].Nodup)
    (h0 : turn a b c ∈ S) (h1 : turn a d e ∈ S) :
    HasCycle (SimpleGraph.mulCayley S) 8 := by
  let f : Fin 5 → α := ![a,b,c,d,e]
  have hf : Function.Injective f := by
    intro x y e
    simp at h
    fin_cases x <;> fin_cases y <;> first | rfl | (simp [f] at e; grind)
  let ι : Fin 5 ↪ α := ⟨f,hf⟩
  let T : Finset (Equiv.Perm (Fin 5)) := {turn 0 1 2, turn 0 3 4}
  refine cayForward (Equiv.Perm.viaEmbeddingHom ι) (Equiv.Perm.viaEmbeddingHom_injective ι)
    (S := (T : Set _)) ?_ ?_
  · intro x hx
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [embeddedTurn]
      exact h0
    · rw [embeddedTurn]
      exact h1
  · let u : Equiv.Perm (Fin 5) := turn 0 1 2
    let v : Equiv.Perm (Fin 5) := turn 0 3 4
    exact cycleFromList 1 [u, u * v, u * v * u, u * v * u * v⁻¹, u * v * u * v⁻¹ * u, u * v * u * v⁻¹ * u * v, u * v * u * v⁻¹ * u * v * u] rfl (by decide)
      (by decide +kernel) (by decide +kernel)

theorem turnsTwo {a b c d : α} (h : [a,b,c,d].Nodup)
    (h0 : turn a b c ∈ S) (h1 : turn a b d ∈ S) :
    HasCycle (SimpleGraph.mulCayley S) 4 := by
  let f : Fin 4 → α := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro x y e
    simp at h
    fin_cases x <;> fin_cases y <;> first | rfl | (simp [f] at e; grind)
  let ι : Fin 4 ↪ α := ⟨f,hf⟩
  let T : Finset (Equiv.Perm (Fin 4)) := {turn 0 1 2, turn 0 1 3}
  refine cayForward (Equiv.Perm.viaEmbeddingHom ι) (Equiv.Perm.viaEmbeddingHom_injective ι)
    (S := (T : Set _)) ?_ ?_
  · intro x hx
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [embeddedTurn]
      exact h0
    · rw [embeddedTurn]
      exact h1
  · let u : Equiv.Perm (Fin 4) := turn 0 1 2
    let v : Equiv.Perm (Fin 4) := turn 0 1 3
    exact cycleFromList 1 [u, u * v, u * v * u] rfl (by decide)
      (by decide +kernel) (by decide +kernel)

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.starSwaps
#print axioms ErdosGyarfasPowerOfTwoCycles.triSwaps
#print axioms ErdosGyarfasPowerOfTwoCycles.mixedTwo
#print axioms ErdosGyarfasPowerOfTwoCycles.mixedOne
#print axioms ErdosGyarfasPowerOfTwoCycles.turnsOne
#print axioms ErdosGyarfasPowerOfTwoCycles.turnsTwo
