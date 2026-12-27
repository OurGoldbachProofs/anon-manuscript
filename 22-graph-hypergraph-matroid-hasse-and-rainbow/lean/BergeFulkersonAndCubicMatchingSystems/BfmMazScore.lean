import Mathlib.Algebra.Order.BigOperators.Group.Finset
import BergeFulkersonAndCubicMatchingSystems.BfmMazLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Quantitative form of the Petersen obstruction. In an expansion,
the first fifteen positions of each block account for at most fourteen
covered edges. Its last position contributes exactly the contribution
of the original edge under contraction. -/

variable {V E : Type}

def score [Fintype E] (m : Fin 4 → E → ℕ) : ℕ :=
  (Finset.univ.filter fun e => 1 ≤ four m e).card

def firstFour (m : Fin 6 → E → ℕ) (i : Fin 4) : E → ℕ := m i.castSucc.castSucc

def OptimalPrefix [Fintype E] (G : Graph V E) (k : ℕ) : Prop :=
  (∀ m, (∀ i, PM G (m i)) → score m ≤ k) ∧
    ∃ n, (∀ i, PM G (n i)) ∧ Double n ∧ score (firstFour n) = k

def sample (m : Fin 4 → BigE E → ℕ) (e : E) (i : Fin 4) (k : Fin 15) : ℕ :=
  m i (e,k.castSucc)

theorem intersect_one : ∀ i j, i ≠ j →
    (Finset.univ.filter fun e => pTable i e = 1 ∧ pTable j e = 1).card = 1 := by
  decide

theorem permuted_score (σ : Fin 6 ≃ Fin 6) :
    score (firstFour (fun i => pTable (σ i))) = 14 := by
  let m := firstFour (fun i => pTable (σ i))
  have he : ∀ e, (¬1 ≤ four m e) ↔ pTable (σ 4) e = 1 ∧ pTable (σ 5) e = 1 := by
    intro e
    have hh : four m e + pTable (σ 4) e + pTable (σ 5) e = 2 :=
      double_perm pTable_double σ e
    have h₁ := pm_binary (pTable_pm (σ 4)) e
    have h₂ := pm_binary (pTable_pm (σ 5)) e
    omega
  have hmiss : (Finset.univ.filter (fun e => ¬1 ≤ four m e)).card = 1 := by
    simp only [he]
    exact intersect_one _ _ (σ.injective.ne (by decide))
  have ht : score m + (Finset.univ.filter (fun e => ¬1 ≤ four m e)).card =
      (Finset.univ : Finset (Fin 15)).card :=
    Finset.card_filter_add_card_filter_not (fun e => 1 ≤ four m e)
  rw [hmiss, Finset.card_fin] at ht
  change score m = 14
  omega

theorem petersen_optimal : OptimalPrefix petersen 14 :=
  ⟨petersen_upper,pTable,pTable_pm,pTable_double,permuted_score (Equiv.refl _)⟩

variable [DecidableEq V] {G : Graph V E}

theorem sample_pm {m : Fin 4 → BigE E → ℕ} (h : ∀ i, PM (expand G) (m i))
    (e : E) (i : Fin 4) : PM petersen (sample m e i) :=
  close_spoke (block (m i) e) (restrict_valid (h i) e)

theorem score_split [Fintype E] {m : Fin 4 → BigE E → ℕ}
    (h : ∀ i, PM (expand G) (m i)) :
    score m = (∑ e, score (sample m e)) + score (fun i => contract (m i)) := by
  have hv : ∀ e, four m (e,Fin.last 15) = four (fun i => contract (m i)) e := by
    intro e
    have hs : ∀ i, m i (e,Fin.last 15) = contract (m i) e :=
      fun i => (parity _ (restrict_valid (h i) e)).symm
    simp only [four,hs]
  unfold score
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_castSucc (n := 15), hv, Finset.sum_add_distrib]
  simp only [Finset.card_filter]
  rfl

theorem score_upper [Fintype E] {k : ℕ} (h : OptimalPrefix G k)
    (m : Fin 4 → BigE E → ℕ) (hm : ∀ i, PM (expand G) (m i)) :
    score m ≤ Fintype.card E * 14 + k := by
  rw [score_split hm]
  refine Nat.add_le_add ?_ (h.1 _ (fun i => contract_pm (hm i)))
  have ht : (∑ e, score (sample m e)) ≤ ∑ _e : E, (14 : ℕ) :=
    Finset.sum_le_sum (fun e _ => petersen_upper (sample m e) (sample_pm hm e))
  simpa only [Finset.sum_const, Finset.card_univ,smul_eq_mul] using ht

end Bfm.Maz
