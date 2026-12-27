import TotalColoringConjecture.TccCore
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {n : ℕ}

theorem forward (i : Fin (n+3)) : (SimpleGraph.cycleGraph (n+3)).Adj i (i+1) :=
  SimpleGraph.cycleGraph_adj.mpr (.inr (add_sub_cancel_left i 1))

theorem cyclicNeighbors {i j : Fin (n+3)} (h : (SimpleGraph.cycleGraph (n+3)).Adj i j) :
    j = i+1 ∨ i = j+1 := by
  rw [SimpleGraph.cycleGraph_adj,sub_eq_iff_eq_add',sub_eq_iff_eq_add'] at h
  exact h.symm

theorem noBack (i : Fin (n+3)) : i ≠ i+1+1 := by
  rw [ne_eq,add_assoc,left_eq_add]
  exact ne_of_beq_false rfl

theorem cycleBuild {k : ℕ} (v f : Fin (n+3) → ℕ) (b : ∀ i, v i < k ∧ f i < k)
    (ok : ∀ i, v i ≠ v (i+1) ∧ v i ≠ f i ∧ v (i+1) ≠ f i ∧ f i ≠ f (i+1)) :
    Total (SimpleGraph.cycleGraph (n+3)) k := by
  let e := fun i j => if j = i+1 then f i else f j
  have l (i : Fin (n+3)) : e i (i+1) = f i := by simp [e]
  have r (i : Fin (n+3)) : e (i+1) i = f i := by simp [e,noBack]
  refine ⟨v,e,⟨?_,?_,?_,?_⟩,fun i => (b i).1,?_⟩
  · intro i j h
    rcases cyclicNeighbors h with rfl|rfl <;> rw [l,r]
  · intro i j h
    rcases cyclicNeighbors h with rfl|rfl
    · exact (ok i).1
    · exact (ok j).1.symm
  · intro i j h
    rcases cyclicNeighbors h with rfl|rfl
    · rw [l]; exact (ok i).2.1
    · rw [r]; exact (ok j).2.2.1
  · intro i j z h q a
    rcases cyclicNeighbors h with h|h <;> rcases cyclicNeighbors q with q|q
    · exact h.trans q.symm
    · subst i j
      rw [l,r] at a
      exact ((ok z).2.2.2 a.symm).elim
    · subst i z
      rw [r,l] at a
      exact ((ok j).2.2.2 a).elim
    · exact add_right_cancel (h.symm.trans q)
  intro i j h
  rcases cyclicNeighbors h with rfl|rfl
  · rw [l]; exact (b i).2
  · rw [r]; exact (b j).2

def wordV (t i : ℕ) := if i < t then i%3 else (i-t)%2
def wordE (t i : ℕ) := if i < t then (i+2)%3 else (i-t)%2+2

theorem cycleWord {t k : ℕ} (h : t%3 = 0)
    (q : (t = n+3 ∧ k = 3) ∨ (t < n+3 ∧ (n+3-t)%2 = 0 ∧ k = 4)) :
    Total (SimpleGraph.cycleGraph (n+3)) k := by
  apply cycleBuild (fun i => wordV t i.val) (fun i => wordE t i.val)
  · intro i
    unfold wordV wordE
    split <;> omega
  intro i
  have s : (i+1).val = i.val+1 ∨ (i.val = n+2 ∧ (i+1).val = 0) := by
    rw [Fin.val_add_one]
    split
    · subst i; simp
    · exact .inl rfl
  unfold wordV wordE
  split <;> split <;> omega

theorem cycleTriple {v : Fin (n+3) → ℕ} {e : Fin (n+3) → Fin (n+3) → ℕ}
    (p : Valid (SimpleGraph.cycleGraph (n+3)) 3 v e) (i : Fin (n+3)) :
    (if v i = 0 then 1 else 0) + (if v (i+1) = 0 then 1 else 0) +
      (if v (i+1+1) = 0 then 1 else 0) = 1 := by
  have a := forward i
  have b := forward (i+1)
  have := p.vb i
  have := p.vb (i+1)
  have := p.vb (i+1+1)
  have := p.eb a.symm
  have := p.eb b
  have := p.vert a
  have := p.vert b
  have := p.inc a.symm
  have := p.inc b
  have s := p.inc a
  have t := p.inc b.symm
  rw [p.sym a] at s
  rw [p.sym b.symm] at t
  have h : e (i+1) i ≠ e (i+1) (i+1+1) := fun q => noBack i (p.inj a.symm b q)
  split_ifs <;> omega

theorem cyclePeriod (t : Total (SimpleGraph.cycleGraph (n+3)) 3) : 3 ∣ n+3 := by
  obtain ⟨v,e,p⟩ := t
  let c := fun i => if v i = 0 then 1 else (0 : ℕ)
  have q : ∑ i, (c i + c (i+1) + c (i+1+1)) = ∑ _ : Fin (n+3), 1 :=
    Finset.sum_congr rfl (fun i _ => cycleTriple p i)
  have s : ∀ f : Fin (n+3) → ℕ, ∑ i, f (i+1) = ∑ i, f i :=
    fun f => Equiv.sum_comp (Equiv.addRight (1 : Fin (n+3))) f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,s (fun i => c (i+1)),s c,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at q
  exact ⟨∑ i, c i,by omega⟩

theorem cycleExact (hn : 3 ≤ n) :
    Exact (SimpleGraph.cycleGraph n) (if 3 ∣ n then 3 else 4) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  split
  · exact ⟨cycleWord (t := m+3) (by omega) (.inl ⟨rfl,rfl⟩),fun k p => by
      have q := p.star 0
      rw [SimpleGraph.cycleGraph_degree_three_le] at q
      exact q⟩
  refine ⟨?_,fun k p => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one (m+3) with h|h
    · exact cycleWord (t := 0) rfl (.inr ⟨by omega,by omega,rfl⟩)
    · exact cycleWord (t := 3) rfl (.inr ⟨by omega,by omega,rfl⟩)
  by_contra! q
  have := cyclePeriod (p.mono (by omega))
  contradiction

end TotalColoringConjecture
