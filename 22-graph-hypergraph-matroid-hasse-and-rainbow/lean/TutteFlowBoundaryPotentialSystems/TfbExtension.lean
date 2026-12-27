import TutteFlowBoundaryPotentialSystems.TfbPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

section Rim

variable {A : Type} [AddCommGroup A]

def pathOK : List A → A → Prop
  | [], t => t ≠ 0
  | x :: l, t => t ≠ 0 ∧ pathOK l (t-x)

def stops : List A → List A
  | [] => [0]
  | x :: l => 0 :: (stops l).map (fun y => x+y)

theorem prefix_criterion (l : List A) (t : A) : pathOK l t ↔ t ∉ stops l := by
  induction l generalizing t with
  | nil => simp [pathOK, stops]
  | cons x l ih =>
    rw [pathOK, ih, stops, List.mem_cons, List.mem_map, not_or]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro h ⟨a, ha, eq⟩
      apply h
      rw [← eq, add_sub_cancel_left]
      exact ha
    · intro h he
      exact h ⟨t-x, he, by abel⟩

theorem stops_length (l : List A) : (stops l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stops, ih]

theorem spare_shift [Fintype A] [DecidableEq A] (l : List A)
    (small : l.length + 1 < Fintype.card A) : ∃ t, pathOK l t := by
  by_contra! fail
  have h : (stops l).toFinset = Finset.univ := by
    ext t
    have he := fail t
    rw [prefix_criterion, not_not] at he
    simp [he]
  have le := (stops l).toFinset_card_le
  rw [h, Finset.card_univ, stops_length] at le
  omega

theorem closed_rim_criterion (last : A) (l : List A) (bal : l.sum + last = 0) (t : A) :
    (pathOK l t ∧ t - l.sum - last = t) ↔ t ∉ stops l := by
  have eq : t - l.sum - last = t := by rw [sub_sub, bal, sub_zero]
  rw [prefix_criterion, and_iff_left eq]

end Rim

theorem frozen_five : ¬ ∃ t : ZMod 5, pathOK [1,1,1,1] t := by
  rintro ⟨t, ht⟩
  simp only [pathOK] at ht
  revert ht t
  decide

theorem four_or_less (l : List (ZMod 5)) (h : l.length ≤ 3) :
    ∃ t, pathOK l t := by
  apply spare_shift
  rw [ZMod.card]
  omega

theorem quotient_spokes_balanced : (∑ _ : Fin 5, (1 : ZMod 5)) = 0 := by decide

theorem frozen_petersen :
    ¬ ∃ f : Fin 15 → ZMod 5, (∀ e, f e ≠ 0) ∧ boundary petersen f = 0 ∧
      f 10 = 1 ∧ f 11 = 1 ∧ f 12 = 1 ∧ f 13 = 1 ∧ f 14 = 1 := by
  rintro ⟨f, nz, h, a, b, c, d, _⟩
  rw [petersen_rows] at h
  have ha : f 0 - f 4 + f 10 = 0 := congrFun h 0
  have hb : f 1 - f 0 + f 11 = 0 := congrFun h 1
  have hc : f 2 - f 1 + f 12 = 0 := congrFun h 2
  have hd : f 3 - f 2 + f 13 = 0 := congrFun h 3
  rw [a] at ha
  rw [b] at hb
  rw [c] at hc
  rw [d] at hd
  apply frozen_five
  refine ⟨f 4, ?_⟩
  simp only [pathOK]
  rw [show f 4 - 1 = f 0 by linear_combination -ha,
      show f 0 - 1 = f 1 by linear_combination -hb,
      show f 1 - 1 = f 2 by linear_combination -hc,
      show f 2 - 1 = f 3 by linear_combination -hd]
  exact ⟨nz 4, nz 0, nz 1, nz 2, nz 3⟩

section Closure

variable {E : Type}

inductive TwoClosure (base : E → Prop) (circuit : Finset E → Prop) : E → Prop
  | initial (e : E) (h : base e) : TwoClosure base circuit e
  | extend (c : Finset E) (hc : circuit c) (e d : E) (he : e ∈ c)
      (rest : ∀ i ∈ c, i ≠ e → i ≠ d → TwoClosure base circuit i) :
      TwoClosure base circuit e

def BinaryCycle {V : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (c : Finset E) : Prop :=
  boundary G (fun e => if e ∈ c then (1 : ZMod 2) else 0) = 0

end Closure

def rims (e : Fin 15) : Prop := e.val < 10

def petClosure : Fin 15 → Prop := TwoClosure rims (BinaryCycle petersen)

theorem closure_from_two (c : Finset (Fin 15)) (e d : Fin 15)
    (hc : BinaryCycle petersen c) (he : e ∈ c)
    (hr : ∀ i ∈ c, i ≠ e → i ≠ d → i.val < 10) : petClosure e := by
  apply TwoClosure.extend c hc e d he
  intro i hi a b
  exact .initial i (hr i hi a b)

theorem petersen_two_closure : ∀ e, petClosure e := by
  intro e
  by_cases h : e.val < 10
  · exact .initial e h
  have h10 : petClosure 10 := closure_from_two {0,5,7,9,10,11} 10 11
    (by unfold BinaryCycle; funext v; fin_cases v <;> decide) (by decide) (by decide)
  have h11 : petClosure 11 := closure_from_two {0,5,7,9,10,11} 11 10
    (by unfold BinaryCycle; funext v; fin_cases v <;> decide) (by decide) (by decide)
  have h12 : petClosure 12 := closure_from_two {0,1,5,10,12} 12 10
    (by unfold BinaryCycle; funext v; fin_cases v <;> decide) (by decide) (by decide)
  have h13 : petClosure 13 := closure_from_two {3,4,8,10,13} 13 10
    (by unfold BinaryCycle; funext v; fin_cases v <;> decide) (by decide) (by decide)
  have h14 : petClosure 14 := closure_from_two {4,5,7,10,14} 14 10
    (by unfold BinaryCycle; funext v; fin_cases v <;> decide) (by decide) (by decide)
  fin_cases e <;> first | assumption | exact False.elim (h (by decide))

end Tfb
