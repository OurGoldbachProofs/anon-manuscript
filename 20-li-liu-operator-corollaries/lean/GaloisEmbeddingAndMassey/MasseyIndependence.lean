import GaloisEmbeddingAndMassey.MasseySplice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Cohomology Finset

variable {n : ℕ} {G R : Type*} [TopologicalSpace G] [CommRing R]
variable {s : Finset (Idx n)} {l r a b i j k : Idx n}

variable [Group G] [ContinuousMul G]

/-- Replace the entries one by one, first by span and then by left endpoint.
Each replacement extends on a shorter chain and changes the full value by a boundary. -/
theorem compare_values {m : ℕ} (zero : AllZero G R n m) (size : (gap s l r).card ≤ m)
    (ends : cell s l r l r) {A B : Array1 G R n} (ha : Proper s l r A)
    (hb : Proper s l r B) (edge : SameEdges s l r A B) :
    Exact (value s A l r - value s B l r) := by
  suffices step : ∀ u : ℕ, u ≤ score l r → ∃ C : Array1 G R n, Proper s l r C ∧
      SameEdges s l r C B ∧ Exact (value s A l r - value s C l r) ∧
      ∀ i j, cell s l r i j → score i j < u → C i j = B i j by
    obtain ⟨C,_,_,eq,fit⟩ := step (score l r) le_rfl
    rwa [value_congr ends fit] at eq
  intro u
  induction u with
  | zero =>
    intro _
    exact ⟨A,ha,edge,⟨0,by rw [map_zero,sub_self]⟩,fun _ _ _ h => by omega⟩
  | succ u ih =>
    intro cap
    obtain ⟨C,hc,ce,eq,fit⟩ := ih (Nat.le_of_succ_le cap)
    by_cases need : ∃ i j, cell s l r i j ∧ score i j = u ∧ C i j ≠ B i j
    · obtain ⟨i,j,c,atU,diff⟩ := need
      have p : ¬(i = l ∧ j = r) := by
        rintro ⟨rfl,rfl⟩
        omega
      have d : Closed (B i j - C i j) := by
        unfold Closed
        rw [map_sub,hb i j c p,hc i j c p,
          value_congr (A := C) (B := B) c (by rw [atU]; exact fit),sub_self]
      obtain ⟨D,hd,leave,fixed,eq'⟩ :=
        one_change ends zero size hc c (fun e => diff (ce i j c e)) d
      have immobile (a b : Idx n) (x : cell s l r a b) (e : score a b < u) : D a b = C a b := by
        apply leave a b x
        intro bigger
        have w : cell s a b i j := ⟨c.1,c.2.1,bigger.1,c.2.2.2.1,bigger.2⟩
        exact (not_lt_of_ge w.score_le) (e.trans_eq atU.symm)
      refine ⟨D,hd,?_,?_,?_⟩
      · intro a b x h
        rw [leave a b x,ce a b x h]
        intro bigger
        have w : cell s a b i j := ⟨c.1,c.2.1,bigger.1,c.2.2.2.1,bigger.2⟩
        exact diff (ce i j c (eq_empty_of_forall_notMem fun k hk => by
          have f := w.gap_le hk
          rw [h] at f
          exact notMem_empty _ f))
      · have z := eq.sub eq'
        rwa [sub_sub_sub_cancel_right] at z
      · intro a b x h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|e
        · rw [immobile a b x lt,fit a b x lt]
        · obtain ⟨rfl,rfl⟩ := same_score (atU.trans e.symm) c.2.2.2.1 x.2.2.2.1
          simpa using fixed
    · refine ⟨C,hc,ce,eq,?_⟩
      intro i j c h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|e
      · exact fit i j c lt
      · exact by_contra fun ne => need ⟨i,j,c,e,ne⟩

/-- Containment of zero for all shorter defined products implies uniqueness for them. -/
theorem strong_vanishing {m : ℕ} (weak : Vanishing G R n m) : AllZero G R n m := by
  induction m with
  | zero =>
    intro s l r _ h
    omega
  | succ m ih =>
    have old := ih (fun s l r h e => weak s l r h (e.trans (Nat.lt_succ_self m)))
    intro s l r ends size A ha
    obtain ⟨B,hb,edges,z⟩ := weak s l r ends size A ha
    exact (exact_iff_shift (compare_values old (Nat.le_of_lt_succ size) ends ha hb edges)).mpr z

theorem independent {A B : Array1 G R n} (ends : cell s l r l r)
    (lower : Vanishing G R n (gap s l r).card)
    (ha : Proper s l r A) (hb : Proper s l r B) (edge : SameEdges s l r A B) :
    Exact (value s A l r - value s B l r) :=
  compare_values (strong_vanishing lower) le_rfl ends ha hb edge

open Dwyer

theorem whole_cell (n : ℕ) : cell univ 0 (last n) 0 (last n) :=
  ⟨mem_univ _,mem_univ _,le_rfl,last_pos _,le_rfl⟩

omit [Group G] [ContinuousMul G] in
theorem array_value (A : Family G R n) (i j : Idx n) :
    value univ (entry A) i j = chord A i j := by
  have e : gap univ i j = Ioo i j := by ext k; simp [gap]
  simp only [value,e,chord]

variable [Finite R]

theorem proper_rep {A : Family G R n} (ha : Valid A) :
    Proper univ 0 (last n) (entry A) := by
  intro i j c p
  rw [law,array_value]
  exact (coordinates A).mp ha i j c.2.2.2.1 p

omit [Group G] [ContinuousMul G] [Finite R] in
theorem same_edges {A B : Family G R n}
    (adj : ∀ i j : Idx n, j.val = i.val + 1 → entry A i j = entry B i j) :
    SameEdges univ 0 (last n) (entry A) (entry B) := by
  intro i j c e
  apply adj
  have ij := c.2.2.2.1
  by_contra h
  let k : Idx n := ⟨i.val+1,by unfold Idx at *; omega⟩
  have km : k ∈ gap univ i j :=
    mem_filter.mpr ⟨mem_univ _,by change i.val < i.val+1 ∧ i.val+1 < j.val; unfold Idx at *; omega⟩
  rw [e] at km
  exact notMem_empty _ km

theorem gap_card (n : ℕ) : (gap univ 0 (last n)).card = n := by
  have e : gap univ 0 (last n) = (univ.erase (0 : Idx n)).erase (last n) := by
    ext k
    simp only [gap,mem_filter,mem_erase,mem_univ,true_and,and_true]
    exact ⟨fun p => ⟨p.2.ne,p.1.ne'⟩,
      fun p => ⟨Fin.pos_of_ne_zero p.2,lt_of_le_of_ne (Fin.le_last k) p.1⟩⟩
  rw [e,card_erase_of_mem (by simp [(last_pos n).ne']),card_erase_of_mem (mem_univ _)]
  simp [Idx]

/-- Zero indeterminacy in all lengths, including repeated characters. -/
theorem unique_obstruction {A B : Family G R n} (ha : Valid A) (hb : Valid B)
    (short : Vanishing G R n n)
    (adj : ∀ i j : Idx n, j.val = i.val + 1 → entry A i j = entry B i j) :
    obstruction ha = obstruction hb := by
  have e := independent (whole_cell n) (by rw [gap_card]; exact short)
    (proper_rep ha) (proper_rep hb) (same_edges adj)
  rw [array_value,array_value] at e
  exact (obstruction_eq_iff ha hb).mpr e

/-- A single obstruction then rules out every choice of the higher entries. -/
theorem strict_nonvanishing {A : Family G R n} (ha : Valid A)
    (short : Vanishing G R n n) (nonzero : obstruction ha ≠ 0) :
    ∀ B : Family G R n, Valid B →
      (∀ i j : Idx n, j.val = i.val + 1 → entry A i j = entry B i j) → ¬ Lifts B := by
  intro B hb adj lift
  exact nonzero ((unique_obstruction ha hb short adj).trans ((lift_criterion hb).mp lift))


end Massey
end GaloisEmbeddingAndMassey
