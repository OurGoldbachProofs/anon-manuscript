import TwistCompatibility.Genus2.Family.ExtensionPencils

namespace TwistCompatibility.Genus2.Curves.Extension

/-- Apply a row substitution simultaneously to every option in the remaining blocks. -/
def changeRows (f : List Nat → List Nat) (c : Choices) : Choices :=
  c.map fun b => b.map f

def doubleRows (n : Nat) (m : List Nat) := m.flatMap fun x => [x,timesOmega n x]

/-- Eliminate all pivots of a selected block once, before branching.
The second component retains all options at every subsequent place. -/
def sweep : Nat → List Nat → Choices → Nat × Choices
  | 0, _, c => (0,c)
  | _+1, [], c => (0,c)
  | k+1, x :: m, c =>
      if x == 0 then sweep k m c else
      let f := List.map (clearPivot x)
      let r := sweep k (f m) (changeRows f c)
      (1 + r.1,r.2)

def branches : Nat → Choices → List Nat
  | 0, _ => [0]
  | _+1, [] => [0]
  | k+1, b :: c =>
      b.flatMap fun m =>
        let r := sweep m.length m c
        (branches k r.2).map (r.1 + ·)

def fast (n : Nat) (c : Choices) : List Nat :=
  (branches c.length (changeRows (doubleRows n) c)).map fun r => n - r/2

theorem systems_change (f : List Nat → List Nat) (h : f [] = [])
    (ha : ∀ l r, f (l ++ r) = f l ++ f r) (c : Choices) :
    systems (changeRows f c) = (systems c).map f := by
  induction c with
  | nil => simp [changeRows, systems, h]
  | cons b c ih =>
    rw [show changeRows f (b :: c) = b.map f :: changeRows f c from rfl]
    simp only [systems, ih, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, ha]

theorem sweep_length (m : List Nat) (c : Choices) :
    (sweep m.length m c).2.length = c.length := by
  generalize he : m.length = k
  induction k generalizing m c with
  | zero => simp [sweep]
  | succ k ih =>
    cases m with
    | nil => simp [sweep]
    | cons x m =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [sweep]
      split
      · exact ih m c he
      · simp only [ih _ _ (show (m.map (clearPivot x)).length = k by simpa), changeRows,
          List.length_map]

theorem sweep_rank (m : List Nat) (c : Choices) :
    let r := sweep m.length m c
    ((systems r.2).map rank).map (r.1 + ·) =
      ((systems c).map (m ++ ·)).map rank := by
  dsimp only
  generalize he : m.length = k
  induction k generalizing m c with
  | zero =>
    subst_vars
    have h := List.eq_nil_of_length_eq_zero he
    simp [h,sweep]
  | succ k ih =>
    cases m with
    | nil => simp at he
    | cons x m =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [sweep]
      split
      · rename_i hx
        rw [ih m c he]
        simp [List.map_map,Function.comp_def,rank,eliminate,hx]
      · rename_i hx
        let f := List.map (clearPivot x)
        have hr := ih (f m) (changeRows f c) (by simp [f,he])
        rw [systems_change f rfl (fun l r => List.map_append) c] at hr
        have heq := congrArg (List.map (1 + ·)) hr
        simp only [List.map_map,Function.comp_def,Nat.add_assoc] at heq ⊢
        rw [heq]
        simp [rank,eliminate,hx,f]

theorem branches_rank (c : Choices) :
    branches c.length c = (systems c).map rank := by
  generalize he : c.length = k
  induction k generalizing c with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero he
    subst c
    rfl
  | succ k ih =>
    cases c with
    | nil => simp at he
    | cons b c =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [branches,systems,List.map_flatMap]
      apply congrArg (fun g => b.flatMap g)
      funext m
      dsimp only
      rw [ih _ ((sweep_length m c).trans he)]
      exact sweep_rank m c

/-- A dependent prefix can never give a square matrix of full rank. -/
def independent (m : List Nat) := rank m == m.length

def countFull : Nat → Choices → Nat
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, b :: c =>
    (b.map fun m =>
      let r := sweep m.length m c
      if r.1 == m.length then countFull k r.2 else 0).sum

def tally (n : Nat) (c : Choices) := countFull c.length (changeRows (doubleRows n) c)

theorem rank_length (l : List Nat) : rank l ≤ l.length := by
  unfold rank
  generalize l.length = k
  induction k generalizing l with
  | zero => simp [eliminate]
  | succ k ih =>
    cases l with
    | nil => simp [eliminate]
    | cons x l =>
      rw [eliminate]
      split
      · exact Nat.le_trans (ih _) (Nat.le_succ _)
      · rw [Nat.add_comm]
        exact Nat.succ_le_succ (ih _)

theorem sweep_bound (m : List Nat) (c : Choices) : (sweep m.length m c).1 ≤ m.length := by
  generalize he : m.length = k
  induction k generalizing m c with
  | zero => simp [sweep]
  | succ k ih =>
    cases m with
    | nil => simp [sweep]
    | cons x m =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [sweep]
      split
      · exact Nat.le_trans (ih m c he) (Nat.le_succ _)
      · dsimp only
        rw [Nat.add_comm]
        exact Nat.succ_le_succ (ih _ _ (by simpa))

theorem sweep_full (m : List Nat) (c : Choices) :
    let r := sweep m.length m c
    (systems c).countP (fun u => independent (m ++ u)) =
      if r.1 == m.length then (systems r.2).countP independent else 0 := by
  dsimp only
  generalize he : m.length = k
  induction k generalizing m c with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero he
    simp [h,sweep]
  | succ k ih =>
    cases m with
    | nil => simp at he
    | cons x m =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [sweep]
      split
      · rename_i hx
        have hb := sweep_bound m c
        rw [he] at hb
        rw [ite_eq_right (by simp only [beq_iff_eq]; omega),List.countP_eq_zero]
        intro u _
        have hh := rank_length (m ++ u)
        simp only [independent,List.cons_append,rank,List.length_cons,eliminate,hx,↓reduceIte,
          beq_iff_eq]
        unfold rank at hh
        omega
      · rename_i hx
        let f := List.map (clearPivot x)
        have hr := ih (f m) (changeRows f c) (by simp [f,he])
        rw [systems_change f rfl (fun l r => List.map_append) c,List.countP_map] at hr
        dsimp only
        simp only [Nat.add_comm 1, beq_iff_eq,Nat.succ.injEq] at hr ⊢
        rw [←hr]
        apply List.countP_congr
        intro u _
        simp [independent,rank,eliminate,hx,f,Nat.add_comm 1]

theorem countFull_eq (c : Choices) :
    countFull c.length c = (systems c).countP independent := by
  generalize he : c.length = k
  induction k generalizing c with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero he
    subst c
    rfl
  | succ k ih =>
    cases c with
    | nil => simp at he
    | cons b c =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [countFull,systems,List.countP_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro m _
      dsimp only [Function.comp_def]
      rw [List.countP_map,ih _ ((sweep_length m c).trans he)]
      exact (sweep_full m c).symm

end TwistCompatibility.Genus2.Curves.Extension
