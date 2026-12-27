import TutteFlowBoundaryPotentialSystems.TfbTwoTrees
import TutteFlowBoundaryPotentialSystems.TfbReduction
import TutteFlowBoundaryPotentialSystems.TfbPairSelect
import TutteFlowBoundaryPotentialSystems.TfbRoute
import TutteFlowBoundaryPotentialSystems.TfbLedger
import TutteFlowBoundaryPotentialSystems.TfbThreeTrees
import TutteFlowBoundaryPotentialSystems.TfbTreePack

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb


variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The four-tree criterion, by discarding the fourth tree. -/
theorem four_group (G : Network V E) (h : TreePack G.src G.tgt 4) :
    GroupConnected G (ZMod 3) := by
  obtain ⟨F,d,c⟩ := h
  exact three_group G ⟨fun i => F i.castSucc, fun _ _ n =>
    d _ _ (fun e => n (Fin.castSucc_injective _ e)),fun i => c _⟩

namespace Block

variable [DecidableEq E] {G : Network V E} {X : Finset V} {K : ℕ}

theorem select_solve (R : Region G X K) {t : ℕ} (ht : t = 3 ∨ t = 4)
    (packed : PartitionBound (pins R) t) : Solid G X := by
  have : Nonempty ↥(high G X) := high_exists R
  obtain ⟨a,c,sel,pairs⟩ := pair_select (pins R) t (pin_size R) packed
  have trees := (nash_williams_tutte a c t).mp pairs
  apply raise_solution R a c sel
  rcases ht with rfl|rfl
  · exact three_group _ trees
  · exact four_group _ trees

theorem tax_vanishes (R : Region G X K) (big : 23 ≤ K) : localCost G X = 0 := by
  refine Finset.sum_eq_zero fun e he => bill_zero _ _ ?_
  have := pair_total R he
  omega

theorem billed (R : Region G X K) (h : 20 ≤ K)
    (cost : localCost G X + 3420 * (rim G X).card < 72675 ∨ 23 ≤ K) :
    PartitionBound (pins R) 4 := by
  apply charged R (four K h)
  change localCost G X + 3420 * (rim G X).card < 72675
  rcases cost with good|big
  · exact good
  rw [tax_vanishes R big]
  have := R.out
  omega

theorem untaxed (R : Region G X K) : PartitionBound (pins R) 3 := by
  apply charged R (three K R.level)
  have := R.out
  simp only [expenses,three,extra,Finset.sum_const_zero]
  omega

end Block

theorem four_shore : ShoreStep 23 := by
  intro W F _ _ _ _ G X K thin size mind out large hk cost
  have R : Block.Region G X K := ⟨thin,size,mind,out,large,by omega⟩
  exact Block.select_solve R (.inr rfl) (Block.billed R hk cost)

theorem three_shore : ShoreStep 14 := by
  intro W F _ _ _ _ G X K thin size mind out large hk _
  have R : Block.Region G X K := ⟨thin,size,mind,out,large,by omega⟩
  exact Block.select_solve R (.inl rfl) (Block.untaxed R)

variable [DecidableEq E]

theorem proposition_one (G : Network V E) (h : EdgeConnected G 4) (g : Gap G 6 23) :
    GroupConnected G (ZMod 3) :=
  from_shore four_shore G 23 (by decide) h g (Or.inr le_rfl)

theorem proposition_two (G : Network V E) (h : EdgeConnected G 4) (g : Gap G 6 20)
    (b : Budget G 55575) : GroupConnected G (ZMod 3) :=
  from_shore four_shore G 20 (by decide) h g (Or.inl b)

theorem proposition_two_simple (G : Network V E) (h : EdgeConnected G 4) (g : Gap G 0 20)
    (thin : Thin G) (b : localCost G Finset.univ < 72675) : GroupConnected G (ZMod 3) :=
  simple_from_shore four_shore G 20 (by decide) h g thin (Or.inl b)

/-- Excluding essential bonds of sizes 6 through 13 suffices for every prescription. -/
theorem gap_fourteen (G : Network V E) (h : EdgeConnected G 4) (g : Gap G 6 14) :
    GroupConnected G (ZMod 3) :=
  from_shore three_shore G 14 (by decide) h g (Or.inr le_rfl)

theorem li_li (G : Network V E) (h : EdgeConnected G 4) (g : Gap G 0 14) :
    GroupConnected G (ZMod 3) :=
  gap_fourteen G h (fun X hx _ => g X hx (Nat.zero_le _))

theorem gap_flow (G : Network V E) (h : EdgeConnected G 4) (g : Gap G 6 14) :
    IntegerFlow G 3 :=
  (cyclic_integer_iff G).mp (connected_flow _ (gap_fourteen G h g))

theorem gap_cyclic (G : Network V E) (h : EdgeConnected G 4) (g : Gap G 6 14)
    (k : ℕ) (hk : 3 ≤ k) : GroupConnected G (ZMod k) := by
  rcases hk.eq_or_lt with rfl|lt
  · exact gap_fourteen G h g
  · exact four_edge_cyclic G h k lt

end Tfb
