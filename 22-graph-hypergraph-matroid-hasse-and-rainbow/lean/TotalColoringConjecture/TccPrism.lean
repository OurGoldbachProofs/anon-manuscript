import TotalColoringConjecture.TccProduct
import TotalColoringConjecture.TccCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

abbrev prism (n : ℕ) := SimpleGraph.cycleGraph n □ (⊤ : SimpleGraph Bool)

def column (a : Fin 6) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match a.val with
  | 0 => (0,1,1,2,3)
  | 1 => (2,0,0,1,3)
  | 2 => (1,2,2,0,3)
  | 3 => (2,3,3,1,0)
  | 4 => (1,0,0,3,2)
  | _ => (3,2,2,0,1)

def node (a : Fin 6) (t : Bool) := if t then (column a).1 else (column a).2.1
def rail (a : Fin 6) (t : Bool) := if t then (column a).2.2.1 else (column a).2.2.2.1
def rung (a : Fin 6) := (column a).2.2.2.2

def arc (a b : Fin 6) : Bool := decide (
    (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 0))

theorem columnOK : ∀ a : Fin 6, ∀ t : Bool,
    node a t < 4 ∧ rail a t < 4 ∧ rung a < 4 ∧ node a t ≠ rung a ∧
    rail a t ≠ rung a ∧ node a t ≠ rail a t ∧ node a t ≠ node a (!t) := by decide +kernel

theorem arcOK : ∀ a b : Fin 6, arc a b → ∀ t : Bool, node a t ≠ node b t ∧
    rail a t ≠ node b t ∧ rail a t ≠ rail b t ∧ rail a t ≠ rung b := by decide +kernel

def tile (t i : ℕ) : Fin 6 :=
  if i < t then ⟨i%3,by omega⟩ else
    if (i-t)%4 = 0 then 0 else ⟨(i-t)%4+2,by omega⟩

variable {n : ℕ}

theorem tileNext {t : ℕ} (h : t ≤ n+3) (p : t%3 = 0) (q : (n+3-t)%4 = 0)
    (i : Fin (n+3)) : arc (tile t i.val) (tile t (i+1).val) := by
  have s : (i+1).val = i.val+1 ∨ (i.val = n+2 ∧ (i+1).val = 0) := by
    rw [Fin.val_add_one]
    split
    · subst i; simp
    · exact .inl rfl
  have zero : tile t 0 = 0 := by unfold tile; split_ifs <;> ext <;> simp; omega
  rcases s with s|⟨hi,s⟩
  · rw [s]
    by_cases l : i.val + 1 = t
    · subst t
      simp [tile,arc,Fin.ext_iff]
      omega
    simp only [arc,decide_eq_true_eq,Fin.ext_iff,tile]
    split_ifs <;> norm_num <;> omega
  rw [s,zero,hi]
  by_cases g : t = n+3
  · subst t
    simp [tile,arc,Fin.ext_iff]
    omega
  simp only [arc,decide_eq_true_eq,Fin.ext_iff,tile]
  split_ifs <;> norm_num <;> omega

theorem prismFour (h : n+3 ≠ 5) : Total (prism (n+3)) 4 := by
  obtain ⟨len,a,b,c⟩ : ∃ t, t ≤ n+3 ∧ t%3 = 0 ∧ (n+3-t)%4 = 0 := by
    by_cases q : (n+3)%3 = 0
    · exact ⟨n+3,by omega,q,by omega⟩
    by_cases p : (n+3)%3 = 1
    · exact ⟨n+3-4,by omega,by omega,by omega⟩
    exact ⟨n+3-8,by omega,by omega,by omega⟩
  let s := fun i : Fin (n+3) => tile len i.val
  let v := fun x : Fin (n+3) × Bool => node (s x.1) x.2
  let e := fun x y : Fin (n+3) × Bool =>
    if x.1 = y.1 then rung (s x.1) else
    if y.1 = x.1+1 then rail (s x.1) x.2 else rail (s y.1) y.2
  have ok : ∀ i t, node (s i) t ≠ node (s (i+1)) t ∧
      rail (s i) t ≠ node (s (i+1)) t ∧ rail (s i) t ≠ rail (s (i+1)) t ∧
      rail (s i) t ≠ rung (s (i+1)) := fun i => arcOK _ _ (tileNext a b c i)
  have l (i : Fin (n+3)) (t : Bool) : e (i,t) (i+1,t) = rail (s i) t := by
    simp [e,(forward i).ne]
  have r (i : Fin (n+3)) (t : Bool) : e (i+1,t) (i,t) = rail (s i) t := by
    simp [e,(forward i).ne.symm,noBack]
  have casesP : ∀ {i j : Fin (n+3)} {t u : Bool}, (prism (n+3)).Adj (i,t) (j,u) →
      (j = i ∧ u = !t) ∨ (j = i+1 ∧ u = t) ∨ (i = j+1 ∧ u = t) := by
    intro i j t u h'
    change ((SimpleGraph.cycleGraph _).Adj i j ∧ t = u) ∨ (t ≠ u ∧ i = j) at h'
    rcases h' with ⟨q,rfl⟩|⟨q,z⟩
    · exact .inr ((cyclicNeighbors q).imp (fun w => ⟨w,rfl⟩) (fun w => ⟨w,rfl⟩))
    · exact .inl ⟨z.symm,(by decide : ∀ x y : Bool, x ≠ y → y = !x) t u q⟩
  refine ⟨v,e,⟨?_,?_,?_,?_⟩,fun x => (columnOK _ _).1,?_⟩
  · rintro ⟨i,t⟩ ⟨j,u⟩ h'
    rcases casesP h' with ⟨x,w⟩|⟨x,w⟩|⟨x,w⟩ <;> subst u <;> first | subst j | subst i
    · simp [e]
    · rw [l,r]
    · rw [r,l]
  · rintro ⟨i,t⟩ ⟨j,u⟩ h'
    rcases casesP h' with ⟨x,w⟩|⟨x,w⟩|⟨x,w⟩ <;> subst u <;> first | subst j | subst i
    · exact (columnOK _ _).2.2.2.2.2.2
    · exact (ok i t).1
    · exact (ok j t).1.symm
  · rintro ⟨i,t⟩ ⟨j,u⟩ h'
    rcases casesP h' with ⟨x,w⟩|⟨x,w⟩|⟨x,w⟩ <;> subst u <;> first | subst j | subst i
    · simpa [e,v] using (columnOK (s i) t).2.2.2.1
    · rw [l]; exact (columnOK _ _).2.2.2.2.2.1
    · rw [r]; exact (ok j t).2.1.symm
  · rintro ⟨i,t⟩ ⟨j,u⟩ ⟨k,w⟩ h' q' eq
    rcases casesP h' with ⟨x,x'⟩|⟨x,x'⟩|⟨x,x'⟩ <;> subst u <;>
      rcases casesP q' with ⟨y,y'⟩|⟨y,y'⟩|⟨y,y'⟩ <;> subst w
    · rw [x,y]
    · subst j k; rw [l] at eq
      exact ((columnOK (s i) t).2.2.2.2.1 (by simpa [e] using eq.symm)).elim
    · subst j i; rw [r] at eq
      exact ((ok k t).2.2.2 (by simpa [e] using eq.symm)).elim
    · subst j k; rw [l] at eq
      exact ((columnOK (s i) t).2.2.2.2.1 (by simpa [e] using eq)).elim
    · rw [x,y]
    · subst j i; rw [l,r] at eq
      exact ((ok k t).2.2.1 eq.symm).elim
    · subst k i; rw [r] at eq
      exact ((ok j t).2.2.2 (by simpa [e] using eq)).elim
    · subst k i; rw [r,l] at eq
      exact ((ok j t).2.2.1 eq).elim
    · rw [add_right_cancel (x.symm.trans y)]
  rintro ⟨i,t⟩ ⟨j,u⟩ h'
  rcases casesP h' with ⟨x,w⟩|⟨x,w⟩|⟨x,w⟩ <;> subst u <;> first | subst j | subst i
  · simpa [e] using (columnOK (s i) t).2.2.1
  · rw [l]; exact (columnOK _ _).2.1
  · rw [r]; exact (columnOK _ _).2.1

theorem prismDegree (x : Fin (n+3) × Bool) :
    deg (prism (n+3)) x = 3 := by
  classical
  rw [deg_eq,SimpleGraph.degree_boxProd,SimpleGraph.cycleGraph_degree_three_le,
    SimpleGraph.IsRegularOfDegree.top.degree_eq]
  rfl

end TotalColoringConjecture
