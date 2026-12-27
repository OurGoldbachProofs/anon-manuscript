import TotalColoringConjecture.TccStrip
import TotalColoringConjecture.TccRemove

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {H : SimpleGraph V} {n : ℕ} {f : ℕ → V}

structure Chain (H : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ ⦃i j⦄, i ≤ n → j ≤ n → f i = f j → i = j
  adj : ∀ i < n, H.Adj (f i) (f (i+1))

def Inside (n : ℕ) (f : ℕ → V) (x : V) : Prop := ∃ i ≤ n, f i = x

theorem Chain.reverse (h : Chain H n f) : Chain H n (fun i => f (n-i)) := by
  constructor
  · intro i j hi hj w
    have := h.inj (Nat.sub_le _ _) (Nat.sub_le _ _) w
    omega
  · intro i hi
    have r := (h.adj (n-(i+1)) (by omega)).symm
    rwa [show n-(i+1)+1 = n-i by omega] at r

theorem Chain.append (h : Chain H n f) {x : V} (q : H.Adj (f n) x)
    (r : ¬ Inside n f x) : ∃ g, Chain H (n+1) g := by
  refine ⟨fun i => if i = n+1 then x else f i,?_,?_⟩
  · intro i j hi hj t
    split at t <;> split at t
    · omega
    · exact (r ⟨j,by omega,t.symm⟩).elim
    · exact (r ⟨i,by omega,t⟩).elim
    · exact h.inj (by omega) (by omega) t
  intro i hi
  by_cases p : i = n
  · simpa [p] using q
  simpa [p,show i ≠ n+1 by omega] using h.adj i (by omega)

variable [Fintype V]

theorem longest (q : ∃ x y, H.Adj x y) : ∃ n f, 1 ≤ n ∧ Chain H n f ∧
    ¬ ∃ g, Chain H (n+1) g := by
  classical
  let S := (Finset.range (Fintype.card V)).filter fun n => ∃ g, Chain H n g
  have mem : ∀ {n g}, Chain H n g → n ∈ S := by
    intro n g h
    have b := Fintype.card_le_of_injective (fun i : Fin (n+1) => g i.val)
      (fun i j w => Fin.ext (h.inj (by omega) (by omega) w))
    rw [Fintype.card_fin] at b
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b, g,h⟩
  obtain ⟨x,y,h⟩ := q
  have one : 1 ∈ S := by
    apply mem (g := fun i => if i = 0 then x else y)
    constructor
    · intro i j hi hj w
      split at w <;> split at w
      · omega
      · exact (h.ne w).elim
      · exact (h.ne w.symm).elim
      · omega
    · intro i hi
      simpa [show i = 0 by omega] using h
  obtain ⟨n,a,b⟩ := Finset.exists_max_image S id ⟨1,one⟩
  obtain ⟨g,t⟩ := (Finset.mem_filter.mp a).2
  refine ⟨n,g,b 1 one,t,?_⟩
  rintro ⟨l,p⟩
  exact Nat.not_succ_le_self n (b _ (mem p))

theorem twoNbr {x y z : V} (a : H.Adj x y) (b : H.Adj x z) (c : y ≠ z) : 2 ≤ deg H x := by
  classical
  have s : ({y,z} : Finset V) ⊆ nb H x := by
    intro v t
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl
    · exact memnb.mpr a
    · exact memnb.mpr b
  simpa [Finset.card_pair c,deg] using Finset.card_le_card s

theorem Chain.internal (h : Chain H n f) {i : ℕ} (p : 0 < i) (q : i < n) :
    2 ≤ deg H (f i) ∧ (deg H (f i) ≤ 2 → ∀ x, H.Adj (f i) x →
      x = f (i-1) ∨ x = f (i+1)) := by
  classical
  have a : H.Adj (f i) (f (i-1)) := by
    simpa [Nat.sub_add_cancel p] using (h.adj (i-1) (by omega)).symm
  have b := h.adj i q
  have c : f (i-1) ≠ f (i+1) := fun r => by
    have := h.inj (by omega) (by omega) r
    omega
  refine ⟨twoNbr a b c,?_⟩
  intro d x t
  by_contra! w
  have l := Finset.card_le_card (show ({x,f (i-1),f (i+1)} : Finset V) ⊆ nb H (f i) by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> apply memnb.mpr <;> assumption)
  rw [Finset.card_insert_of_notMem (by simp [w.1,w.2]),Finset.card_pair c] at l
  exact absurd l (Nat.not_le.mpr (show deg H (f i) < 2+1 by omega))

theorem Chain.closed (h : Chain H n f) (d : ∀ x, deg H x ≤ 2)
    (m : ¬ ∃ g, Chain H (n+1) g) {x y : V} (p : Inside n f x) (r : H.Adj x y) :
    Inside n f y := by
  obtain ⟨i,hi,rfl⟩ := p
  by_cases a : i = 0
  · subst i
    have t : Inside n (fun j => f (n-j)) y := by
      by_contra z
      exact m (h.reverse.append (by simpa using r) z)
    obtain ⟨j,_,q⟩ := t
    exact ⟨n-j,Nat.sub_le _ _,q⟩
  by_cases t : i = n
  · subst i
    exact Classical.byContradiction fun z => m (h.append r z)
  rcases (h.internal (by omega : 0 < i) (by omega)).2 (d _) y r with e|e
  · exact ⟨i-1,by omega,e.symm⟩
  · exact ⟨i+1,by omega,e.symm⟩

def Wrap (H : SimpleGraph V) (f : ℕ → V) (n : ℕ) := 2 ≤ n ∧ H.Adj (f n) (f 0)

theorem Chain.ordered (h : Chain H n f) (d : ∀ x, deg H x ≤ 2)
    {i j : ℕ} (t : i < j) (b : j ≤ n) (a : H.Adj (f i) (f j)) :
    Step n (Wrap H f n) i j ∨ Step n (Wrap H f n) j i := by
  by_cases u : j = i+1
  · exact .inl (.inl ⟨by omega,u⟩)
  have v : i = 0 := by
    by_contra z
    rcases (h.internal (by omega : 0 < i) (by omega)).2 (d _) _ a with w|w <;>
      have := h.inj b (by omega) w <;> omega
  have w : j = n := by
    by_contra z
    rcases (h.internal (by omega : 0 < j) (by omega)).2 (d _) _ a.symm with r|r <;>
      have := h.inj (by omega) (by omega) r <;> omega
  subst i j
  exact .inr (.inr ⟨⟨by omega,a.symm⟩,rfl,rfl⟩)

theorem Chain.steps (h : Chain H n f) (d : ∀ x, deg H x ≤ 2)
    {i j : ℕ} (t : i ≤ n) (b : j ≤ n) (a : H.Adj (f i) (f j)) :
    Step n (Wrap H f n) i j ∨ Step n (Wrap H f n) j i := by
  rcases lt_trichotomy i j with u|u|u
  · exact h.ordered d u b a
  · exact (a.ne (congrArg f u)).elim
  · exact (h.ordered d u t a.symm).symm

end TotalColoringConjecture
