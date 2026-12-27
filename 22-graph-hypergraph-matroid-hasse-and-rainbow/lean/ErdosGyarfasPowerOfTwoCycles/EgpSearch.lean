import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} {n : ℕ}

def rowGraph (D : V → List V) : SimpleGraph V where
  Adj x y := y ∈ D x ∧ x ∈ D y ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

instance (D : V → List V) [DecidableEq V] : DecidableRel (rowGraph D).Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ D x ∧ x ∈ D y ∧ x ≠ y))

def Cubic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 3

theorem cubicRows [Fintype V] [DecidableEq V] (D : V → List V)
    (h : ∀ x, (D x).Nodup ∧ (D x).length = 3 ∧ ∀ y ∈ D x, x ∈ D y ∧ x ≠ y) :
    Cubic (rowGraph D) := by
  intro x
  have he : (rowGraph D).neighborFinset x = (D x).toFinset := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', (h x).2.2 y h'⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he,
    List.toFinset_card_of_nodup (h x).1, (h x).2.1]

def exclude [DecidableEq V] (D : V → List V) (root : V) :
    ℕ → V → List V → Bool
  | 0, x, _ => !(D x).contains root
  | k + 1, x, seen =>
    (D x).all fun y => seen.contains y || exclude D root k y (y :: seen)

theorem excludeAt [DecidableEq V] (D : V → List V)
    (f : Fin (n+1) → V) (hi : Function.Injective f)
    (ha : ∀ i, f (next i) ∈ D (f i))
    (h : exclude D (f 0) n (f 0) [f 0] = true) : False := by
  have step (k i : ℕ) (e : i + k = n) (seen : List V)
      (past : ∀ j : Fin (n+1), f j ∈ seen → j.val ≤ i)
      (hs : exclude D (f 0) k (f ⟨i, by omega⟩) seen = true) : False := by
    induction k generalizing i seen with
    | zero =>
      have he : next (⟨i, by omega⟩ : Fin (n+1)) = 0 := by
        apply Fin.ext
        simp [next, show i = n by omega]
      have hx := ha ⟨i, by omega⟩
      rw [he] at hx
      simp [exclude, hx] at hs
    | succ k ih =>
      let j : Fin (n+1) := ⟨i+1, by omega⟩
      have he : next (⟨i, by omega⟩ : Fin (n+1)) = j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt j.isLt
      have hx := ha ⟨i, by omega⟩
      rw [he] at hx
      rw [exclude, List.all_eq_true] at hs
      have hh := hs (f j) hx
      have hn : f j ∉ seen := fun hj => (Nat.not_succ_le_self i) (past j hj)
      simp [hn] at hh
      refine ih (i+1) (by omega) (f j :: seen) ?_ hh
      intro a hmem
      rcases List.mem_cons.mp hmem with h' | h'
      · rw [hi h']
      · exact (past a h').trans (Nat.le_succ _)
  refine step n 0 (by simp) [f 0] ?_ h
  intro j hj
  rw [hi (List.mem_singleton.mp hj)]
  exact le_rfl

theorem excludeSound [DecidableEq V] (D : V → List V)
    (h : ∀ x, exclude D x n x [x] = true) : ¬ HasCycle (rowGraph D) (n+1) := by
  intro hc
  obtain ⟨_,f,hi,ha⟩ := cycleCriterion.mp hc
  exact excludeAt D f hi (fun i => (ha i).1) (h _)

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.cubicRows
#print axioms ErdosGyarfasPowerOfTwoCycles.excludeAt
#print axioms ErdosGyarfasPowerOfTwoCycles.excludeSound
