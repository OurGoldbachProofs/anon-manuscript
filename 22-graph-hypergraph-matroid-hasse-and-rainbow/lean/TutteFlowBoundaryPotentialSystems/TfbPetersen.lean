import TutteFlowBoundaryPotentialSystems.TfbLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def petersen : Network (Fin 10) (Fin 15) where
  src := ![0,1,2,3,4,5,6,7,8,9,0,1,2,3,4]
  tgt := ![1,2,3,4,0,7,8,9,5,6,5,6,7,8,9]

def fiveValues : Fin 15 → ℤ := ![1,2,1,3,2,2,3,3,1,4,1,-1,1,-2,1]

theorem petersen_five_flow : IntegerFlow petersen 5 := by
  refine ⟨fiveValues, by decide, ?_⟩
  funext v
  fin_cases v <;> decide

theorem petersen_mod_five : HasFlow petersen (ZMod 5) :=
  (cyclic_integer_iff petersen).mpr petersen_five_flow

def equations {A : Type} [AddCommGroup A] (f : Fin 15 → A) : Fin 10 → A :=
  ![f 0 - f 4 + f 10, f 1 - f 0 + f 11, f 2 - f 1 + f 12, f 3 - f 2 + f 13,
    f 4 - f 3 + f 14, f 5 - f 8 - f 10, f 6 - f 9 - f 11, f 7 - f 5 - f 12,
    f 8 - f 6 - f 13, f 9 - f 7 - f 14]

theorem petersen_rows {A : Type} [AddCommGroup A] (f : Fin 15 → A) :
    boundary petersen f = equations f := by
  funext v
  fin_cases v <;> simp [boundary_apply, petersen, equations, Fin.sum_univ_succ] <;> abel

def feasibleRim (a b c d : ZMod 4) : Prop :=
  ∃ t : ZMod 4, t ≠ 0 ∧ t-a ≠ 0 ∧ t-a-b ≠ 0 ∧ t-a-b-c ≠ 0 ∧ t-a-b-c-d ≠ 0

instance (a b c d : ZMod 4) : Decidable (feasibleRim a b c d) := by
  unfold feasibleRim
  infer_instance

theorem pentagon_test :
    ∀ a b c d e : ZMod 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
      a+b+c+d+e = 0 → feasibleRim a b c d → ¬feasibleRim a c e b := by
  decide +kernel

theorem petersen_no_mod_four : ¬ HasFlow petersen (ZMod 4) := by
  rintro ⟨f,hn,h⟩
  rw [petersen_rows] at h
  have a : f 0 - f 4 + f 10 = 0 := congrFun h 0
  have b : f 1 - f 0 + f 11 = 0 := congrFun h 1
  have c : f 2 - f 1 + f 12 = 0 := congrFun h 2
  have d : f 3 - f 2 + f 13 = 0 := congrFun h 3
  have e : f 4 - f 3 + f 14 = 0 := congrFun h 4
  have r : f 5 - f 8 - f 10 = 0 := congrFun h 5
  have s : f 6 - f 9 - f 11 = 0 := congrFun h 6
  have t : f 7 - f 5 - f 12 = 0 := congrFun h 7
  have u : f 9 - f 7 - f 14 = 0 := congrFun h 9
  apply pentagon_test _ _ _ _ _ (hn 10) (hn 11) (hn 12) (hn 13) (hn 14)
  · linear_combination a + b + c + d + e
  · refine ⟨f 4, hn 4, ?_, ?_, ?_, ?_⟩
    · rw [show f 4 - f 10 = f 0 by linear_combination -a]
      exact hn 0
    · rw [show f 4 - f 10 - f 11 = f 1 by linear_combination -a - b]
      exact hn 1
    · rw [show f 4 - f 10 - f 11 - f 12 = f 2 by linear_combination -a - b - c]
      exact hn 2
    · rw [show f 4 - f 10 - f 11 - f 12 - f 13 = f 3 by linear_combination -a - b - c - d]
      exact hn 3
  · refine ⟨-f 8, neg_ne_zero.mpr (hn 8), ?_, ?_, ?_, ?_⟩
    · rw [show -f 8 - f 10 = -f 5 by linear_combination r]
      exact neg_ne_zero.mpr (hn 5)
    · rw [show -f 8 - f 10 - f 12 = -f 7 by linear_combination r + t]
      exact neg_ne_zero.mpr (hn 7)
    · rw [show -f 8 - f 10 - f 12 - f 14 = -f 9 by linear_combination r + t + u]
      exact neg_ne_zero.mpr (hn 9)
    · rw [show -f 8 - f 10 - f 12 - f 14 - f 11 = -f 6 by linear_combination r + t + u + s]
      exact neg_ne_zero.mpr (hn 6)

theorem petersen_no_four_flow : ¬ IntegerFlow petersen 4 :=
  fun h => petersen_no_mod_four ((cyclic_integer_iff petersen).mpr h)

def allBits (n : ℕ) (P : (Fin n → Bool) → Bool) : Bool :=
  match n with
  | 0 => P Fin.elim0
  | m+1 => allBits m (fun f => P (Fin.cons false f)) &&
      allBits m (fun f => P (Fin.cons true f))

theorem allBits_sound (n : ℕ) (P : (Fin n → Bool) → Bool)
    (h : allBits n P = true) (s : Fin n → Bool) : P s = true := by
  induction n with
  | zero =>
    have e : s = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [e]
    exact h
  | succ m ih =>
    rw [allBits, Bool.and_eq_true] at h
    let t : Fin m → Bool := fun i => s i.succ
    have he : Fin.cons (s 0) t = s := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hs : P (Fin.cons (s 0) t) = true := by
      cases s 0
      · exact ih _ h.1 t
      · exact ih _ h.2 t
    rwa [he] at hs

def mixed {n : ℕ} (s : Fin n → Bool) : Prop :=
  (∃ u, s u = true) ∧ (∃ v, s v = false)

instance {n : ℕ} (s : Fin n → Bool) : Decidable (mixed s) := by
  unfold mixed
  infer_instance

def sizeOfSide {n : ℕ} (s : Fin n → Bool) : ℕ :=
  ∑ i, if s i then 1 else 0

def petCutCheck (s : Fin 10 → Bool) : Bool :=
  decide ((mixed s → 3 ≤ cut petersen s) ∧
    (3 ≤ sizeOfSide s → sizeOfSide s ≤ 7 → 5 ≤ cut petersen s))

theorem allBits_complete (n : ℕ) (P : (Fin n → Bool) → Bool)
    (h : ∀ s, P s = true) : allBits n P = true := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [allBits, Bool.and_eq_true]
    exact ⟨ih _ (fun _ => h _), ih _ (fun _ => h _)⟩

def bitWeight (a : Bool) : ℕ := if a then 1 else 0

def changeCost (a b : Bool) : ℕ := if a = b then 0 else 1

def marked (a b c d e : Bool) : ℕ :=
  bitWeight a + bitWeight b + bitWeight c + bitWeight d + bitWeight e

def outerCost (a b c d e : Bool) : ℕ :=
  changeCost a b + changeCost b c + changeCost c d + changeCost d e + changeCost e a

def innerCost (a b c d e : Bool) : ℕ :=
  changeCost a c + changeCost b d + changeCost c e + changeCost d a + changeCost e b

def spokeCost (a b c d e f g h i j : Bool) : ℕ :=
  changeCost a f + changeCost b g + changeCost c h + changeCost d i + changeCost e j

theorem ring_profile : ∀ a b c d e : Bool, marked a b c d e ≤ 5 ∧
    (0 < marked a b c d e → marked a b c d e < 5 →
      2 ≤ outerCost a b c d e ∧ 2 ≤ innerCost a b c d e) ∧
    (2 ≤ marked a b c d e → marked a b c d e ≤ 3 →
      5 ≤ outerCost a b c d e + innerCost a b c d e) := by
  decide +kernel

theorem match_profile : ∀ a b : Bool,
    bitWeight a ≤ bitWeight b + changeCost a b ∧
    bitWeight b ≤ bitWeight a + changeCost a b ∧
    (changeCost a b = 0 → a = b) := by decide

theorem spokes_profile (a b c d e f g h i j : Bool) :
    marked a b c d e ≤ marked f g h i j + spokeCost a b c d e f g h i j ∧
    marked f g h i j ≤ marked a b c d e + spokeCost a b c d e f g h i j ∧
    (spokeCost a b c d e f g h i j = 0 → a = f ∧ b = g ∧ c = h ∧ d = i ∧ e = j) := by
  have ea := match_profile a f
  have eb := match_profile b g
  have ec := match_profile c h
  have ed := match_profile d i
  have ee := match_profile e j
  unfold marked spokeCost
  refine ⟨by omega, by omega, ?_⟩
  intro eq
  exact ⟨ea.2.2 (by omega), eb.2.2 (by omega), ec.2.2 (by omega),
    ed.2.2 (by omega), ee.2.2 (by omega)⟩

theorem petersen_bound (a b c d e f g h i j : Bool) :
    let n := marked a b c d e + marked f g h i j
    let m := outerCost a b c d e + innerCost f g h i j + spokeCost a b c d e f g h i j
    (0 < n → n < 10 → 3 ≤ m) ∧ (3 ≤ n → n ≤ 7 → 5 ≤ m) := by
  dsimp only
  have ha := ring_profile a b c d e
  have hb := ring_profile f g h i j
  obtain ⟨u,v,z⟩ := spokes_profile a b c d e f g h i j
  by_cases hz : spokeCost a b c d e f g h i j = 0
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := z hz
    omega
  · omega

theorem mixed_bounds {n : ℕ} (s : Fin n → Bool) (h : mixed s) :
    0 < sizeOfSide s ∧ sizeOfSide s < n := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  constructor
  · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨u, Finset.mem_univ _, by simp [hu]⟩
  · have bound : sizeOfSide s < ∑ _ : Fin n, (1 : ℕ) := by
      exact Finset.sum_lt_sum (fun _ _ => by split <;> decide)
        ⟨v, Finset.mem_univ _, by simp [hv]⟩
    simpa using bound

theorem pet_cut_test : allBits 10 petCutCheck = true := by
  refine allBits_complete _ _ fun s => ?_
  unfold petCutCheck
  rw [decide_eq_true_eq]
  have bound :
      (0 < sizeOfSide s → sizeOfSide s < 10 → 3 ≤ cut petersen s) ∧
        (3 ≤ sizeOfSide s → sizeOfSide s ≤ 7 → 5 ≤ cut petersen s) := by
    have h := petersen_bound (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
    simp only [marked, bitWeight, outerCost, innerCost, spokeCost, changeCost, add_assoc] at h
    simp [cut, petersen, Fin.sum_univ_succ]
    simp only [sizeOfSide, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact h
  exact ⟨fun h => bound.1 (mixed_bounds s h).1 (mixed_bounds s h).2, bound.2⟩

theorem petersen_three_connected : EdgeConnected petersen 3 := by
  intro s hs ht
  exact (of_decide_eq_true (allBits_sound 10 petCutCheck pet_cut_test s)).1 ⟨hs, ht⟩

theorem petersen_large_shores (s : Fin 10 → Bool) (lo : 3 ≤ sizeOfSide s)
    (hi : sizeOfSide s ≤ 7) : 5 ≤ cut petersen s :=
  (of_decide_eq_true (allBits_sound 10 petCutCheck pet_cut_test s)).2 lo hi

theorem petersen_bridgeless : Bridgeless petersen := by
  intro s he
  by_cases h : mixed s
  · have hh := petersen_three_connected s h.1 h.2
    omega
  have const : ∀ u v, s u = s v := by
    intro u v
    cases hu : s u <;> cases hv : s v
    · rfl
    · exact False.elim (h ⟨⟨v,hv⟩, ⟨u,hu⟩⟩)
    · exact False.elim (h ⟨⟨u,hu⟩, ⟨v,hv⟩⟩)
    · rfl
  have z : cut petersen s = 0 :=
    Finset.sum_eq_zero (fun e _ => ite_eq_left (const (petersen.src e) (petersen.tgt e)))
  exact Nat.zero_ne_one (z.symm.trans he)

end Tfb
