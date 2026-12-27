import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import BergeFulkersonAndCubicMatchingSystems.BfmMazAlign
import BergeFulkersonAndCubicMatchingSystems.BfmMazReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! The local construction works both ways. A double cover of G
lifts by permuting one Petersen table separately at each old edge. -/

variable {V E : Type}

theorem expansion_order [Fintype V] [Fintype E] :
    Fintype.card (BigV V E) = Fintype.card V + Fintype.card E * 10 := by
  simp [BigV, Fintype.card_sum, Fintype.card_prod]

theorem expansion_size [Fintype E] :
    Fintype.card (BigE E) = Fintype.card E * 16 := by
  simp [BigE, Fintype.card_prod]

def foldIndex (j : Fin 16) : Fin 15 := ⟨min j.val 14, by omega⟩

def liftRow (σ : E → Fin 6 ≃ Fin 6) (i : Fin 6) (p : BigE E) : ℕ :=
  pTable (σ p.1 i) (foldIndex p.2)

theorem pTable_double : Double pTable := by
  unfold Double
  decide

theorem lift_double (σ : E → Fin 6 ≃ Fin 6) : Double (liftRow σ) := by
  intro p
  exact double_perm pTable_double (σ p.1) (foldIndex p.2)

theorem lift_valid (σ : E → Fin 6 ≃ Fin 6) (e : E) (i : Fin 6) :
    valid (block (liftRow σ i) e) := by
  intro v
  have h := pTable_pm (σ e i)
  fin_cases v
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7
  · exact h 8
  · exact h 9

variable [DecidableEq V] {G : Graph V E}

theorem lift_port (σ : E → Fin 6 ≃ Fin 6) (i : Fin 6) (v : V) (e : E) :
    liftRow σ i (port G v e) = pTable (σ e i) 14 := by
  unfold port
  split <;> rfl

theorem lift_pm (σ : E → Fin 6 ≃ Fin 6) (i : Fin 6) {x : E → ℕ}
    (hx : PM G x) (ha : ∀ e, x e = pTable (σ e i) 14) : PM (expand G) (liftRow σ i) := by
  rintro (v | ⟨e,j⟩)
  · change degree (fun e => liftRow σ i (port G v e)) (G.star v) = 1
    have hk : (fun e => liftRow σ i (port G v e)) = x :=
      funext (fun e => (lift_port σ i v e).trans (ha e).symm)
    rw [hk]
    exact hx v
  · exact lift_valid σ e i j

theorem lift_bf (h : BF G) : BF (expand G) := by
  obtain ⟨m, hm, hc⟩ := h
  have hσ := fun e => align_one hc pTable_double hm pTable_pm e 14
  choose σ hσ using hσ
  exact ⟨liftRow σ, fun i => lift_pm σ i (hm i) (fun e => hσ e i), lift_double σ⟩

theorem local_mazzuoccolo (G : Graph V E) : BF G ↔ FiveCover (expand G) :=
  ⟨fun h => bf_to_five (lift_bf h), expansion_five_to_bf⟩

theorem expansion_bf_iff (G : Graph V E) : BF (expand G) ↔ BF G :=
  ⟨expansion_bf_to_bf, lift_bf⟩

theorem expansion_index_five [Nonempty E] (h : BF G) :
    FiveCover (expand G) ∧ ¬ FourCover (expand G) :=
  ⟨(local_mazzuoccolo G).mp h, expansion_no_four G⟩

end Bfm.Maz
