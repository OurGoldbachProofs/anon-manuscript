import ErdosHajnalBlockadesAndSixVertexSystems.EhbCModules
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCColumns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {n x : ℕ}

theorem every_fin {p : ℕ → Bool} : every p n = true ↔ ∀ i : Fin n, p i = true := by
  rw [every_iff]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem some_fin {p : ℕ → Bool} : someOf p n = true ↔ ∃ i : Fin n, p i = true := by
  rw [someOf_iff]
  exact ⟨fun ⟨i,hi,a⟩ => ⟨⟨i,hi⟩, a⟩, fun ⟨i,a⟩ => ⟨i,i.isLt,a⟩⟩

def modMask (n x m : ℕ) : Bool :=
  someOf (fun i => bitAt m i && someOf (fun j => bitAt m j && i != j) n) n &&
  someOf (fun k => !(bitAt m k)) n &&
  every (fun k => bitAt m k ||
    every (fun i => !bitAt m i ||
      every (fun j => !bitAt m j || (link x k i == link x k j)) n) n) n

def splitCode (n x : ℕ) : Bool := someOf (modMask n x) (2^n)

def moduleTest {V : Type} (H : SimpleGraph V) (S : Set V) : Prop :=
  (∃ i ∈ S, ∃ j ∈ S, i ≠ j) ∧ (∃ k, k ∉ S) ∧
    ∀ k, k ∉ S → ∀ i ∈ S, ∀ j ∈ S, H.Adj k i ↔ H.Adj k j

def bitSet (n m : ℕ) : Set (Fin n) := {i | bitAt m i = true}

theorem test_mask (m : ℕ) :
    modMask n x m = true ↔ moduleTest (graph n x) (bitSet n m) := by
  simp only [modMask, moduleTest, graph, bitSet, Set.mem_ofPred_eq, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', some_fin, every_fin, bne_iff_ne, beq_iff_eq,
    ← Fin.ne_iff_vne, Bool.not_eq_true, and_assoc]
  have b (x y : Bool) : x = y ↔ (x = true ↔ y = true) := Bool.eq_iff_iff
  simp only [← Bool.not_eq_true, or_iff_not_imp_left, not_not]
  simp only [← b]

theorem set_realized (S : Set (Fin n)) : ∃ m < 2 ^ n, bitSet n m = S := by
  classical
  let f (i : ℕ) : Bool := if h : i < n then decide (⟨i,h⟩ ∈ S) else false
  obtain ⟨m, hm, a⟩ := mask_exists n f
  refine ⟨m, hm, ?_⟩
  ext i
  change bitAt m i = true ↔ i ∈ S
  rw [bitAt_eq, a _ i.isLt]
  simp [f, i.isLt]

theorem split_iff : splitCode n x = true ↔ HasModule (graph n x) := by
  rw [splitCode, someOf_iff]
  constructor
  · rintro ⟨m, _, hm⟩
    exact ⟨_, (test_mask _).mp hm⟩
  · rintro ⟨S, h⟩
    obtain ⟨m, hm, rfl⟩ := set_realized S
    exact ⟨m, hm, (test_mask _).mpr h⟩

theorem prime_iff : IsPrime (graph n x) ↔ splitCode n x = false := by
  rw [IsPrime, ← split_iff, Bool.not_eq_true]

end Ehb
