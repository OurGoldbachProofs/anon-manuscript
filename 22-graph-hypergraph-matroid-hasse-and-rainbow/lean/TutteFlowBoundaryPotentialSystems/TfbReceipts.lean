import TutteFlowBoundaryPotentialSystems.TfbParts
import TutteFlowBoundaryPotentialSystems.TfbTariff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Block

variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Network V E} {X : Finset V} {K : ℕ}

variable [Fintype V] [DecidableEq E] {I : Type} (R : Region G X K) (p : ↥(high G X) → I)

noncomputable def factor : ℚ := by
  classical
  exact if ∃ i, exceptional R p i then 0 else 1

theorem factor_nn : 0 ≤ factor R p := by
  unfold factor
  split <;> norm_num

variable [Fintype I]

noncomputable def pay (e : E) : ℚ :=
  ∑ i, if e ∈ rim G (part R p i) then rate R p i else 0

theorem pay_tip {e : E} (v : ↥(high G X))
    (h : ∀ i, e ∈ rim G (part R p i) ↔ p v = i) :
    pay R p e = rate R p (p v) := by
  classical
  simp [pay,h]

theorem pay_off {e : E} (h : ∀ i, e ∉ rim G (part R p i)) : pay R p e = 0 := by
  simp [pay,h]

theorem pay_rim (P : Many p) (B : Tariff K) {e : E} (he : e ∈ rim G X) :
    pay R p e ≤ factor R p * B.loss := by
  obtain ⟨v,hv,hi⟩ : ∃ v ∈ X, e ∈ rim G {v} := by
    simp only [border,Finset.mem_singleton] at he ⊢
    by_cases h : G.src e ∈ X
    · exact ⟨G.src e,h,by grind⟩
    · exact ⟨G.tgt e,by grind,by grind⟩
  have d := root_total R he hv hi
  have := R.level
  let w : ↥(high G X) := ⟨v, high_mem.mpr ⟨hv,by omega⟩⟩
  have inpart (i : I) : e ∈ rim G (part R p i) ↔ p w = i := by
    rw [← high_in R p w i]
    change e ∈ rim G (part R p i) ↔ v ∈ _
    have := sub R p i
    simp only [border,Finset.mem_singleton] at he hi ⊢
    grind
  rw [pay_tip R p w inpart]
  by_cases h : ∃ i, exceptional R p i
  · obtain ⟨i,h⟩ := h
    have cov := covers R p h (.inr he)
    have ii := sub R p i
    have eq : p w = i := (inpart i).mp (by simp only [border] at he ⊢; grind)
    rw [eq,rate_off R p h]
    exact mul_nonneg (factor_nn R p) (by exact_mod_cast B.positive)
  · simp only [factor,h,↓reduceIte,one_mul]
    exact (rate_cap R p P w (by omega : 0 < K - 3) (by omega) d).trans B.outside

noncomputable def credit (B : Tariff K) (j : Obj G X) : ℚ := by
  classical
  exact if Crosses (pins R j) p then (B.unit : ℚ) else 0

theorem pay_star (P : Many p) (B : Tariff K) (s : ↥(low G X)) :
    (∑ e ∈ rim G {s.val}, pay R p e) ≤ credit R p B (.inr s) := by
  classical
  have fee (e : ↥(rim G {s.val})) (i : I) :
      e.val ∈ rim G (part R p i) ↔ ¬ ((∀ j, p (nb R s j) = i) ↔ p (nb R s e) = i) := by
    rw [border, ← low_in R p s i, ← high_in R p (nb R s e) i]
    change _ ↔ ¬(s.val ∈ _ ↔ tip G s e ∈ _)
    rcases tip_spec e.property with ⟨a,b,_⟩ | ⟨a,b,_⟩
    · rw [a,b]
    · rw [a,b]
      tauto
  unfold credit
  split
  next hc =>
    have mixed (i : I) : ¬∀ j, p (nb R s j) = i := by
      intro h
      obtain ⟨u,hu,v,hv,ne⟩ := hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact ne ((h j).trans (h k).symm)
    calc
      _ ≤ ∑ _e ∈ rim G {s.val}, (58140 : ℚ) / ((K - 2 : ℕ) : ℚ) := by
        refine Finset.sum_le_sum fun e he => ?_
        let u : ↥(rim G {s.val}) := ⟨e,he⟩
        rw [pay_tip R p (nb R s u) (fun i => by
          change u.val ∈ _ ↔ _
          rw [fee u i]
          have := mixed i
          tauto)]
        have := R.level
        exact rate_cap R p P _ (by omega) (by omega) (spoke R s.property he).2.2
      _ ≤ _ := by
        have h : (rim G {s.val}).card = 4 := (low_mem.mp s.property).2
        simpa [h] using B.spoke
  next hc =>
    apply le_of_eq
    refine Finset.sum_eq_zero fun e he => pay_off R p fun i => ?_
    rw [fee ⟨e,he⟩,not_not]
    refine ⟨fun h => h _, fun h j => ?_⟩
    have mem (u : ↥(rim G {s.val})) : nb R s u ∈ pins R (.inr s) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ u)
    exact (not_ne_iff.mp fun ne => hc ⟨_,mem j,_,mem ⟨e,he⟩,ne⟩).trans h


theorem high_fee (P : Many p) (B : Tariff K) (w : ↥(high G X)) :
    rate R p (p w) ≤ (B.unit : ℚ) := by
  have := R.level
  have b : (14535:ℚ) ≤ B.unit := by exact_mod_cast B.scale
  apply (rate_cap R p P w (by decide : 0 < 5) (by omega) (high_mem.mp w.property).2).trans
  exact le_trans (by norm_num) b

def extra (G : Network V E) (B : Tariff K) (e : E) : ℤ :=
  B.tax (deg G (G.src e)) (deg G (G.tgt e))

theorem edge_rates (P : Many p) (B : Tariff K) (e : ↥(spanEdges G (high G X))) :
    rate R p (p (left e)) + rate R p (p (right e)) ≤
    (B.unit:ℚ) + factor R p * extra G B e := by
  have he : e.val ∈ spanEdges G X := inner_mono (Finset.filter_subset _ _) e.property
  by_cases ex : ∃ i, exceptional R p i
  · simp only [factor,ex,↓reduceIte,zero_mul,add_zero]
    obtain ⟨i,hi⟩ := ex
    rcases covers R p hi (.inl he) with a|a
    · rw [(high_in R p (left e) i).mp a, rate_off R p hi,zero_add]
      exact high_fee R p P B _
    · rw [(high_in R p (right e) i).mp a, rate_off R p hi,add_zero]
      exact high_fee R p P B _
  simp only [factor,ex,↓reduceIte,one_mul]
  have h := R.level
  have d := (high_mem.mp (left e).property).2
  have f := (high_mem.mp (right e).property).2
  have bound (w : ↥(high G X)) (dw : 5 ≤ deg G w) :=
    rate_cap R p P w (by omega : 0 < min K (deg G w)) (min_le_left _ _) (min_le_right _ _)
  exact (add_le_add (bound _ d) (bound _ f)).trans (B.edge _ _ d f (pair_total R he))

theorem pay_ordinary (P : Many p) (B : Tariff K) (e : ↥(spanEdges G (high G X))) :
    pay R p e ≤ credit R p B (.inl e) + factor R p * extra G B e := by
  classical
  have eq (i : I) : e.val ∈ rim G (part R p i) ↔ ¬(p (left e) = i ↔ p (right e) = i) := by
    rw [← high_in,← high_in,border]
    rfl
  by_cases h : p (left e) = p (right e)
  · rw [pay_off R p (fun i => by simp [eq i,h])]
    apply add_nonneg
    · have ht := B.scale
      unfold credit
      split <;> norm_cast
      omega
    · exact mul_nonneg (factor_nn R p) (by exact_mod_cast B.taxPos _ _)
  have cr : Crosses (pins R (.inl e)) p :=
    ⟨left e,by simp [pins],right e,by simp [pins],h⟩
  simp only [credit,cr,↓reduceIte]
  refine le_trans ?_ (edge_rates R p P B e)
  have form (i : I) : (if e.val ∈ rim G (part R p i) then rate R p i else 0) =
      (if p (left e) = i then rate R p i else 0) + (if p (right e) = i then rate R p i else 0) := by
    have := eq i
    split_ifs <;> grind
  simp [pay,form,Finset.sum_add_distrib]

end Tfb.Block
