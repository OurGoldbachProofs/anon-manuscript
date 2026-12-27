import TutteFlowBoundaryPotentialSystems.TfbPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

def tau3 (d b : ℕ) : ℕ :=
  if d % 2 = 0 then (if b % 3 = 0 then 0 else 2)
  else if b % 3 = 0 then 3 else 1

def deficit (d b : ℕ) : ℕ := 4 + tau3 d b - d

theorem exact_shortfall (d b : ℕ) (h : 5 ≤ d) :
    deficit d b = if d = 5 ∧ b % 3 = 0 then 2 else 0 := by
  unfold deficit tau3
  split_ifs <;> omega

theorem no_pointwise_discount (w : Fin 3 → ℤ)
    (valid : ∀ b : Fin 3, (tau3 5 b.val : ℤ) ≤ w b) :
    ¬ ∀ b, 4 + w b ≤ 5 := by
  intro h
  have k : (3 : ℤ) ≤ w 0 := valid 0
  have p := h 0
  omega

theorem two_edges_cover : ∀ b : ZMod 3,
    ∃ a c : ZMod 3, a ≠ 0 ∧ c ≠ 0 ∧ a+c = b := by decide

theorem two_neutral_pairs_fail (a b c d e : ZMod 3)
    (x : a+b = 0) (y : c+d = 0) (z : e ≠ 0) : a+b+c+d+e ≠ 0 := by
  rw [x, zero_add, y, zero_add]
  exact z

def dipole : Network (Fin 2) (Fin 5) where
  src _ := 0
  tgt _ := 1

theorem dipole_five_connected : EdgeConnected dipole 5 := by
  intro s a b
  have h : allBits 2 (fun t => decide (mixed t → 5 ≤ cut dipole t)) = true := by decide
  exact (of_decide_eq_true (allBits_sound _ _ h s)) ⟨a,b⟩

theorem dipole_cut_loss :
    cut dipole ![true,false] = 5 ∧ deficit (cut dipole ![true,false]) 0 = 2 := by decide

theorem dipole_flow : HasFlow dipole (ZMod 3) := by
  refine ⟨![1,1,1,1,-1], by decide, ?_⟩
  funext v
  fin_cases v <;> decide

section WeightedCuts

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def shore (s : V → Bool) (b : V → ℤ) : ℤ := ∑ v, if s v then b v else 0

def charge (G : Network V E) (s : V → Bool) (b : V → ℤ) : ℤ :=
  (max 0 (|shore s b| - (cut G s : ℤ))) ^ 2

theorem cut_bound (G : Network V E) (s : V → Bool) (f : E → ℤ)
    (unit : ∀ e, f e = 1 ∨ f e = -1) : |shore s (boundary G f)| ≤ (cut G s : ℤ) := by
  have formula : shore s (boundary G f) =
      ∑ e, ((if s (G.src e) then f e else 0) - (if s (G.tgt e) then f e else 0)) := by
    unfold shore
    have distSum (v : V) (a : E → ℤ) :
        (if s v then ∑ i, a i else 0) = ∑ i, if s v then a i else 0 := by
      cases s v <;> simp
    simp only [boundary_apply, distSum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    have key (v u : V) :
        (if s v then (if u = v then f e else 0) else 0) =
        (if u = v then (if s u then f e else 0) else 0) := by
      by_cases he : u = v
      · subst v
        simp
      · simp [he]
    have dist (v : V) (a b : ℤ) :
        (if s v then a-b else 0) = (if s v then a else 0) - (if s v then b else 0) := by
      split <;> simp
    simp only [dist, key, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [formula, cut, Nat.cast_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro e _
  rcases unit e with a | a <;> rw [a] <;>
    cases s (G.src e) <;> cases s (G.tgt e) <;> decide

theorem realized_charge_zero (G : Network V E) (s : V → Bool) (f : E → ℤ)
    (unit : ∀ e, f e = 1 ∨ f e = -1) : charge G s (boundary G f) = 0 := by
  have le := sub_nonpos.mpr (cut_bound G s f unit)
  simp [charge, max_eq_left le]

end WeightedCuts

def triplePair : Network (Fin 6) (Fin 15) where
  src := ![0,0,0,0,1,3,3,3,3,4,0,1,1,2,2]
  tgt := ![1,1,2,2,2,4,4,5,5,5,3,4,4,5,5]

def badLift : Fin 6 → ℤ := ![3,3,3,-3,-3,-3]
def goodLift : Fin 6 → ℤ := ![3,3,-3,-3,-3,3]
def firstThree : Fin 6 → Bool := ![true,true,true,false,false,false]
def goodSigns : Fin 15 → ℤ := ![1,-1,1,1,1,-1,1,-1,-1,-1,1,1,1,1,-1]

theorem triple_pair_five : EdgeConnected triplePair 5 := by
  intro s a b
  have h : allBits 6 (fun t => decide (mixed t → 5 ≤ cut triplePair t)) = true := by
    decide +kernel
  exact (of_decide_eq_true (allBits_sound _ _ h s)) ⟨a,b⟩

theorem local_data_agree :
    (∑ i, badLift i) = 0 ∧ (∑ i, goodLift i) = 0 ∧
    (∀ i, |badLift i| = 3 ∧ |goodLift i| = 3 ∧
      cut triplePair (fun j => decide (j = i)) = 5) := by decide +kernel

theorem same_vertex_cost (w : ℤ → ℤ) :
    (∑ i, w (badLift i)) = ∑ i, w (goodLift i) := by
  simp [Fin.sum_univ_succ, badLift, goodLift]
  abel

theorem exact_penalty : charge triplePair firstThree badLift = 16 := by decide +kernel

theorem good_lift_exists : (∀ e, goodSigns e = 1 ∨ goodSigns e = -1) ∧
    boundary triplePair goodSigns = goodLift := by
  refine ⟨by decide, ?_⟩
  funext v
  fin_cases v <;> decide +kernel

theorem impossible_lift :
    ¬ ∃ f : Fin 15 → ℤ, (∀ e, f e = 1 ∨ f e = -1) ∧ boundary triplePair f = badLift := by
  rintro ⟨f, unit, h⟩
  have e := realized_charge_zero triplePair firstThree f unit
  rw [h, exact_penalty] at e
  contradiction

end Tfb
