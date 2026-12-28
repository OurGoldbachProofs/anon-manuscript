import CaccettaHaggkvistFlagAlgebraSystems.ChcIndAlpha
import CaccettaHaggkvistFlagAlgebraSystems.ChcTransBall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} {A : V → V → Prop} {S : Finset V} {x y z : V} {k i j : ℕ}

/-- A bound for the independence number on a specified set. -/
def Cap (A : V → V → Prop) (S : Finset V) (a : ℕ) : Prop :=
  ∀ T ⊆ S, Independent A T → T.card ≤ a

theorem Cap.mono {T : Finset V} (h : Cap A S k) (ht : T ⊆ S) : Cap A T k :=
  fun U hu => h U (Finset.Subset.trans hu ht)

theorem Cap.drop {T : Finset V} (h : Cap A S k) (ht : T ⊆ S)
    (hx : x ∈ S) (hg : ∀ y ∈ T, CSS.gap A x y) : Cap A T (k-1) := by
  classical
  intro U hu hi
  have hn : x ∉ U := fun he => (hg x (hu he)).1 rfl
  have hI : Independent A (insert x U) := by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with he | ha' <;>
      rcases Finset.mem_insert.mp hb with he' | hb'
    · exact (ne (he.trans he'.symm)).elim
    · rw [he]; exact (hg b (hu hb')).2.1
    · rw [he']; exact (hg a (hu ha')).2.2
    · exact hi _ ha' _ hb' ne
  have hc := h _ (Finset.insert_subset hx (Finset.Subset.trans hu ht)) hI
  rw [Finset.card_insert_of_notMem hn] at hc
  omega

theorem Cap.pos (h : Cap A S k) (hx : x ∈ S) : 0 < k := by
  have hh : Independent A {x} := by
    intro a ha b hb ne
    exact (ne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  change 1 ≤ k
  simpa using h _ (Finset.singleton_subset_iff.mpr hx) hh

theorem Cap.one (h : Cap A S 1) : IndTwo.Clique A S := by
  classical
  intro a ha b hb ne
  by_contra hn
  have hh : Independent A {a,b} := by
    intro x hx y hy hne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact fun e => hn (.inl e)
    · exact fun e => hn (.inr e)
    · exact (hne rfl).elim
  have hc := h _ (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hh
  simp [ne] at hc

abbrev Walk (A : V → V → Prop) := Moser.Joined A

theorem stay (A : V → V → Prop) (x : V) : Walk A x x 0 := Moser.joined_zero.mpr rfl

theorem single (e : A x y) : Walk A x y 1 := (stay A x).snoc e

theorem append (f : Walk A x y i) (g : Walk A y z j) : Walk A x z (i+j) := by
  induction j generalizing z with
  | zero =>
    have e := Moser.joined_zero.mp g
    exact e ▸ f
  | succ j ih =>
    obtain ⟨t,ht,he⟩ := Moser.joined_succ.mp g
    exact (ih ht).snoc he

theorem shorten (h : ¬ Short A k) (f : Walk A x x i) (hp : 0 < i) (hb : i ≤ k) :
    False := Moser.noReturn_iff.mpr h x i hp hb f

theorem segment {f : ℕ → V} (he : ∀ t < k, A (f t) (f (t+1))) (h : i ≤ j) (hb : j ≤ k) :
    Walk A (f i) (f j) (j-i) := by
  refine ⟨fun t => f (i+t),rfl,?_,fun t ht => ?_⟩
  · dsimp
    rw [Nat.add_sub_of_le h]
  · exact he _ (by omega)

def induced (A : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ A x y

theorem forget (f : Walk (induced A S) x y k) : Walk A x y k := by
  obtain ⟨g,h0,hk,hg⟩ := f
  exact ⟨g,h0,hk,fun i hi => (hg i hi).2.2⟩

theorem target_mem (f : Walk (induced A S) x y k) (hx : x ∈ S) : y ∈ S := by
  cases k with
  | zero => exact Moser.joined_zero.mp f ▸ hx
  | succ k => obtain ⟨_,_,he⟩ := Moser.joined_succ.mp f; exact he.2.1

end Hompe

end Chc
