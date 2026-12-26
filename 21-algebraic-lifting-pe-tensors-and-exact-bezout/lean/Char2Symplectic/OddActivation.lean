import Char2Symplectic.Anchor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian
open scoped symmDiff
variable {I J : Type*} {R F : Set I → Prop} {A Y : Set I} {p : I}

/-- Permit a previously saved exterior tuple of arbitrary weight. -/
inductive WithTuple (R : Set I → Prop) (A : Set I) : Set I → Prop
  | hit {Y : Set I} (h : R Y) : WithTuple R A Y
  | next {Y : Set I} (i : I) (hi : i ∈ A ∆ Y) (X : Set I)
      (hx : X = A ∨ X = Y)
      (smaller : ∀ j ∈ A ∆ Y, WithTuple R A (X ∆ {i,j})) : WithTuple R A Y

theorem tupleSound (h : WithTuple R A Y) (ex : ExchangeLaw F)
    (saved : F A) (current : F Y) : ∃ Z, R Z ∧ F Z := by
  induction h with
  | hit r => exact ⟨_,r,current⟩
  | @next Y i hi X side _ ih =>
    have e : ∃ j ∈ A ∆ Y, F (X ∆ {i,j}) := by
      rcases side with rfl|rfl
      · exact ex saved current i hi
      rw [symmDiff_comm] at hi ⊢
      exact ex current saved i hi
    obtain ⟨j,hj,h⟩ := e
    exact ih j hj h

theorem repairWithTuple (law : ExchangeLaw F) (empty : F ∅)
    (start : R ∅) (saved : Rooted F p A) (now : Rooted F p Y)
    (certificate : Shield R Y ∨ WithTuple R A Y) :
    ∃ Z, R Z ∧ Rooted F p Z := by
  by_cases h : Y = ∅
  · exact ⟨Y,h.symm ▸ start,now⟩
  rcases certificate with sh|cl
  · obtain ⟨Z,_,r,f⟩ := shortcut sh law empty start now h
    exact ⟨Z,r,f⟩
  exact tupleSound cl (rooted_exchange law) saved now

theorem mandatoryDown {S : Set I → Prop} (inc : ∀ Z, R Z → S Z)
    (m : Mandatory S Y) : Mandatory R Y := by
  rcases m with h|⟨U,law,hy,s,b,r⟩
  · exact .inl h
  exact .inr ⟨U,law,hy,s,b,fun Z hu hr => r Z hu (inc Z hr)⟩

/-- On a free vertex no nonempty even tuple survives minimization:
its rooted cut would also contain a feasible singleton. -/
theorem freeVertex (m : Mandatory (fun _ : Set I => True) Y)
    (parity : ∀ i : I, Y ≠ {i}) : Y = ∅ := by
  rcases m with z|⟨U,_,_,⟨i,_,h⟩,_,uniq⟩
  · exact z
  exact False.elim (parity i (uniq _ h trivial).symm)

variable [DecidableEq J]

/-- Trace of changed parities. Two-port moves preserve the entire set
of odd vertices and the last one-port move toggles just its site. -/
inductive WalkParity : Finset J → Prop
  | finish (i : J) : WalkParity {i}
  | pair {s t : Finset J} (h : WalkParity s)
      (unchanged : ∀ j, j ∈ t ↔ j ∈ s) : WalkParity t

omit [DecidableEq J] in
theorem uniqueTerminal {s : Finset J} (w : WalkParity s) :
    ∃ i, ∀ j, j ∈ s ↔ j = i := by
  induction w with
  | finish i => exact ⟨i,fun _ => Finset.mem_singleton⟩
  | pair _ h ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,fun j => (h j).trans (hi j)⟩

/-- At an inactive vertex either only odd tuples were added, or the
current relation is free. In either case every nonterminal is true
and will survive all later replacements. -/
theorem keepNonterminal (S : Set I → Prop)
    (inc : ∀ Z, R Z → S Z) (start : R ∅) (yes : S Y)
    (parity : ∀ i : I, Y ≠ {i}) (test : (S Y → R Y) ∨ (∀ Z, S Z))
    (m : Mandatory S Y) : R Y ∧ Mandatory R Y := by
  refine ⟨?_,mandatoryDown inc m⟩
  rcases test with r|all
  · exact r yes
  have eq : S = fun _ => True := funext fun z => propext ⟨fun _ => trivial,fun _ => all z⟩
  rw [eq] at m
  rwa [freeVertex m parity]

/-- The exterior at the new anchor works for any later choice of
tables containing mandatory even tuples. No other temporary anchor
is used in this witness. -/
theorem activateOdd (active odds : Finset J) (y : J → Set I)
    (trueTable now : J → Set I → Prop)
    (walk : WalkParity odds)
    (inc : ∀ j Z, trueTable j Z → now j Z)
    (start : ∀ j, trueTable j ∅)
    (live : ∀ j, now j (y j))
    (fixed : ∀ j ∈ active, now j = trueTable j)
    (pair : ∀ j ∉ odds, (∀ i, y j ≠ {i}) ∧
      ((now j (y j) → trueTable j (y j)) ∨ ∀ Z, now j Z) ∧ Mandatory (now j) (y j))
    (bad : ¬ ∀ j, trueTable j (y j)) :
    ∃ a ∈ odds, a ∉ active ∧ ¬trueTable a (y a) ∧
      (insert a active).card = active.card + 1 ∧
      ∀ j, j ≠ a → j ∉ odds ∧ trueTable j (y j) ∧ Mandatory (trueTable j) (y j) := by
  obtain ⟨a,one⟩ := uniqueTerminal walk
  have rest (j : J) (ne : j ≠ a) :
      j ∉ odds ∧ trueTable j (y j) ∧ Mandatory (trueTable j) (y j) := by
    have even := mt (one j).mp ne
    obtain ⟨par,test,m⟩ := pair j even
    exact ⟨even,keepNonterminal (now j) (inc j) (start j) (live j) par test m⟩
  have no : ¬ trueTable a (y a) := by
    intro h
    apply bad
    intro j
    by_cases e : j = a
    · exact e.symm ▸ h
    exact (rest j e).2.1
  have fresh : a ∉ active := fun h => no (by rw [← fixed a h]; exact live a)
  exact ⟨a,(one a).mpr rfl,fresh,no,Finset.card_insert_of_notMem fresh,rest⟩

end Char2Symplectic.Hermitian
