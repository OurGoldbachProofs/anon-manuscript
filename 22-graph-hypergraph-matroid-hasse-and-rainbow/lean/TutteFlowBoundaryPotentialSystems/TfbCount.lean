import TutteFlowBoundaryPotentialSystems.TfbCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

section Collapse

variable {V A : Type} [DecidableEq V] [AddCommGroup A]

def collapse (u v : V) (w : V) : V := if w = u then v else w

def squash (u v : V) (p : V × V) : V × V :=
  (collapse u v p.1, collapse u v p.2)

def merge (u v : V) (b : V → A) : V → A :=
  b - col (u, v) (b u)

theorem merge_sub (u v : V) (a b : V → A) :
    merge u v (a - b) = merge u v a - merge u v b := by
  funext x
  simp only [merge, col, point, Pi.sub_apply]
  split_ifs <;> abel

theorem merge_point (u v w : V) (a : A) :
    merge u v (point w a) = point (collapse u v w) a := by
  by_cases hw : w = u
  · subst w
    unfold merge col
    rw [show point u a u = a from ite_eq_left rfl, show collapse u v u = v from ite_eq_left rfl]
    abel
  · funext x
    simp [merge, col, collapse, hw, point]

theorem merge_col (u v : V) (p : V × V) (a : A) :
    merge u v (col p a) = col (squash u v p) a := by
  unfold col
  rw [merge_sub, merge_point, merge_point]
  rfl

theorem merge_criterion (u v : V) (hne : u ≠ v) (b : V → A) (a : A) :
    b - col (u,v) a = 0 ↔ a = b u ∧ merge u v b = 0 := by
  constructor
  · intro h
    have he := congrFun (sub_eq_zero.mp h) u
    simp [col, point, Ne.symm hne] at he
    exact ⟨he.symm, by rw [← he] at h; exact h⟩
  · rintro ⟨rfl, h⟩
    exact h

end Collapse

section Count

variable {V A : Type} [Fintype V] [DecidableEq V] [AddCommGroup A] [Fintype A]
  [DecidableEq A]

def labelCount : List (V × V) → (V → A) → ℕ
  | [], b => if b = 0 then 1 else 0
  | p :: l, b => ∑ x : A, if x = 0 then 0 else labelCount l (b - col p x)

theorem sum_over_edge (u v : V) (hne : u ≠ v) (l : List (V × V)) (b : V → A) :
    (∑ x : A, labelCount l (b - col (u,v) x)) =
      labelCount (l.map (squash u v)) (merge u v b) := by
  induction l generalizing b with
  | nil =>
    simp only [List.map_nil, labelCount, merge_criterion u v hne, ite_and]
    simp
  | cons p l ih =>
    simp only [List.map_cons, labelCount]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y = 0
    · simp [hy]
    simp only [hy, ↓reduceIte]
    rw [← merge_col, ← merge_sub, ← ih]
    apply Finset.sum_congr rfl
    intro x _
    rw [sub_right_comm]

theorem deletion_contraction (u v : V) (hne : u ≠ v) (l : List (V × V)) (b : V → A) :
    labelCount ((u,v) :: l) b + labelCount l b =
      labelCount (l.map (squash u v)) (merge u v b) := by
  rw [← sum_over_edge u v hne, labelCount]
  have h : labelCount l b = ∑ x : A, if x = 0 then labelCount l b else 0 := by simp
  conv => lhs; rhs; rw [h]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · have hz : col (u,v) (0 : A) = 0 := by funext i; simp [col, point]
    simp [hx, hz]
  · simp [hx]

theorem loop_count (u : V) (l : List (V × V)) (b : V → A) :
    labelCount ((u,u) :: l) b = (Fintype.card A - 1) * labelCount l b := by
  have hz (x : A) : col (u,u) x = 0 := sub_self _
  rw [labelCount]
  simp only [hz, sub_zero]
  have he (x : A) : (if x = 0 then 0 else labelCount l b) =
      (if x ≠ 0 then labelCount l b else 0) := by
    by_cases hx : x = 0 <;> simp [hx]
  simp only [he, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun x : A => x ≠ 0) = Finset.univ.erase 0 := by
    ext x
    simp
  rw [hf, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul]

theorem count_by_order {B : Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (same : Fintype.card A = Fintype.card B) (l : List (V × V)) :
    labelCount l (0 : V → A) = labelCount l (0 : V → B) := by
  suffices hp : ∀ n : ℕ, ∀ a : List (V × V), a.length = n →
      labelCount a (0 : V → A) = labelCount a (0 : V → B) from hp _ l rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    have e := List.length_eq_zero_iff.mp ha
    simp [e, labelCount]
  | succ n ih =>
    intro a ha
    cases a with
    | nil => simp at ha
    | cons p t =>
      obtain ⟨u,v⟩ := p
      have ht : t.length = n := Nat.succ.inj ha
      by_cases h : u = v
      · subst v
        rw [loop_count, loop_count, same, ih t ht]
      have zA : merge u v (0 : V → A) = 0 := by funext x; simp [merge, col, point]
      have zB : merge u v (0 : V → B) = 0 := by funext x; simp [merge, col, point]
      have hA := deletion_contraction u v h t (0 : V → A)
      have hB := deletion_contraction u v h t (0 : V → B)
      rw [zA, ih t ht, ih (t.map (squash u v)) (by rw [List.length_map, ht])] at hA
      rw [zB] at hB
      exact Nat.add_right_cancel (hA.trans hB.symm)

end Count

section Witness

variable {V E A : Type} [Fintype V] [DecidableEq V] [AddCommGroup A] [Fintype A]
  [DecidableEq A]

theorem count_positive (G : Network V E) (l : List E) (hl : l.Nodup) (b : V → A) :
    0 < labelCount (l.map (edge G)) b ↔
    ∃ f : E → A, (∀ e ∈ l, f e ≠ 0) ∧
      (l.map fun e => col (edge G e) (f e)).sum = b := by
  classical
  induction l generalizing b with
  | nil =>
    by_cases hb : b = 0
    · subst b
      exact ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => by simp [labelCount]⟩
    · simp [labelCount, hb, Ne.symm hb]
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, labelCount]
    constructor
    · intro pos
      obtain ⟨x, hx, px⟩ : ∃ x : A, x ≠ 0 ∧ 0 < labelCount (l.map (edge G))
          (b - col (edge G a) x) := by
        by_contra! h
        have hz : (∑ x : A, if x = 0 then 0 else
            labelCount (l.map (edge G)) (b - col (edge G a) x)) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          split
          · rfl
          · rename_i ne
            exact Nat.eq_zero_of_le_zero (h x ne)
        exact (Nat.ne_of_gt pos) hz
      obtain ⟨f,hf,he⟩ := (ih ht _).mp px
      let g := Function.update f a x
      have same (e : E) (h : e ∈ l) : g e = f e := by
        have ne : e ≠ a := fun q => ha (q ▸ h)
        exact Function.update_of_ne ne _ _
      have ga : g a = x := Function.update_self _ _ _
      refine ⟨g, ?_, ?_⟩
      · intro e h
        rcases List.mem_cons.mp h with rfl | hm
        · exact ga.symm ▸ hx
        · rw [same e hm]
          exact hf e hm
      · have eq : (l.map fun e => col (edge G e) (g e)) =
            (l.map fun e => col (edge G e) (f e)) :=
          List.map_congr_left (fun e h => by rw [same e h])
        rw [List.map_cons, List.sum_cons, eq, ga, he]
        abel
    · rintro ⟨f, nf, he⟩
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨f a, Finset.mem_univ _, ?_⟩
      rw [ite_eq_right (nf a List.mem_cons_self)]
      apply (ih ht _).mpr
      refine ⟨f, fun e h => nf e (List.mem_cons_of_mem _ h), ?_⟩
      rw [List.map_cons, List.sum_cons] at he
      rw [← he]
      abel

theorem flow_count_positive [Fintype E] (G : Network V E) :
    HasFlow G A ↔ 0 < labelCount ((Finset.univ : Finset E).toList.map (edge G))
      (0 : V → A) := by
  rw [count_positive G _ (Finset.nodup_toList _)]
  simp [HasFlow, Realizes, boundary, Finset.sum_map_toList]

theorem group_order_iff [Fintype E] {B : Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (G : Network V E) (same : Fintype.card A = Fintype.card B) :
    HasFlow G A ↔ HasFlow G B := by
  rw [flow_count_positive, flow_count_positive, count_by_order same]

end Witness

end Tfb
