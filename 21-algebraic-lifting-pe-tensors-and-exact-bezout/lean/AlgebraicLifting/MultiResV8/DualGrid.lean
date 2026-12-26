import AlgebraicLifting.MultiResV8.DualLinear

/-! Split one product at a time. Its two smaller dual problems cost the sum of their numbers of tests. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 

variable {ι β I K : Type} [Fintype ι] [Fintype β] [Fintype I] [DecidableEq β] [Field K]

variable {τ : ι → β} {t : Params ι β K} {r : I ↪ Option ι}
  {m : β → ℕ} {μ : Module.Dual K (Poly τ K)}
  [DecidableEq I] {S : I → Finset (Label β)}

def restrictBy (μ : Module.Dual K (Poly τ K)) (f : Poly τ K) : Module.Dual K (Poly τ K) :=
  μ.comp (LinearMap.mulRight K f)

omit [Fintype β] in
theorem support_factor (hs : Supported τ m μ) (i : Option ι) (a : Label β) :
    Supported τ (fun j => m j - (if a.1 = j then 1 else 0))
      (restrictBy μ (factor τ t i a)) := by
  intro p j n hp hn
  dsimp only at hn
  exact hs _ j _ (hp.mul (linear_hom τ a.1 (t (i,a)) j)) (by omega)

omit [Fintype β] [Fintype I] in
theorem restrict_ann (h : Annihilates τ t r S μ) (i : I) (a : Label β) (ha : a ∈ S i) :
    Annihilates τ t r (Function.update S i ((S i).erase a))
      (restrictBy μ (factor τ t (r i) a)) := by
  intro k p
  change μ (p * split τ t (r k) _ * factor τ t (r i) a) = 0
  by_cases hk : k = i
  · subst k
    rw [Function.update_self,mul_assoc,split,prod_erase_mul _ _ ha]
    exact h i p
  rw [Function.update_of_ne hk,mul_right_comm]
  exact h k _

omit [Fintype β] [Fintype I] in
theorem restrict_ker (h : Annihilates τ t r S μ) (i : I) (a : Label β)
    (hz : restrictBy μ (factor τ t (r i) a) = 0) :
    Annihilates τ t r (Function.update S i {a}) μ := by
  intro k p
  by_cases hk : k = i
  · subst k
    rw [Function.update_self,split,prod_singleton]
    exact DFunLike.congr_fun hz p
  rw [Function.update_of_ne hk]
  exact h k _

def Bounds (τ : ι → β) (m : β → ℕ) (S : I → Finset (Label β)) :=
  ∀ j, occupied S j ≤ m j + dimB τ j

def TestBudget (τ : ι → β) (t : Params ι β K) (r : I ↪ Option ι)
    (m : β → ℕ) (S : I → Finset (Label β)) :=
  ∃ T : Finset (Poly τ K), T.card ≤ (grid τ S).card ∧
    ∀ μ : Module.Dual K (Poly τ K), Supported τ m μ → Annihilates τ t r S μ →
      (∀ p ∈ T, μ p = 0) → μ = 0

theorem linear_tests (a : I → Label β) (hI : Fintype.card ι ≤ Fintype.card I)
    (hm : Bounds τ m (fun i => {a i})) :
    TestBudget τ t r m (fun i => {a i}) := by
  classical
  rcases excess_or_balanced τ (fun i => (a i).1) hI with ⟨j,hj⟩ | hb
  · refine ⟨∅,Nat.zero_le _,fun μ hs h _ => excess_zero hs h hj ?_⟩
    have hu := hm j
    rw [singleton_occupied] at hu
    omega
  refine ⟨{origin τ m},?_,fun μ hs h hz => balanced_zero hs h hb
    (hz _ (mem_singleton_self _))⟩
  rw [card_singleton]
  exact card_pos.mpr ⟨a,(grid_mem _ _ _).mpr ⟨fun _ => mem_singleton_self _,hb⟩⟩

omit [Fintype β] in
theorem merge_tests (i : I) (a : Label β) (ha : a ∈ S i)
    (h₁ : TestBudget τ t r m (Function.update S i {a}))
    (h₂ : TestBudget τ t r (fun j => m j - (if a.1 = j then 1 else 0))
      (Function.update S i ((S i).erase a))) : TestBudget τ t r m S := by
  classical
  obtain ⟨T,hT,ht⟩ := h₁
  obtain ⟨U,hU,hu⟩ := h₂
  refine ⟨T ∪ U.image (· * factor τ t (r i) a),?_,fun μ hs h hμ => ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add hT (card_image_le.trans hU)).trans_eq
      (grid_split τ S i a ha))
  refine ht μ hs (restrict_ker h i a ?_) (fun p hp => hμ _ (mem_union_left _ hp))
  exact hu _ (support_factor hs _ _) (restrict_ann h i a ha)
    (fun p hp => hμ _ (mem_union_right _ (mem_image_of_mem _ hp)))

theorem grid_tests (τ : ι → β) (t : Params ι β K) (r : I ↪ Option ι) (m : β → ℕ)
    (S : I → Finset (Label β)) (hI : Fintype.card ι ≤ Fintype.card I)
    (hm : Bounds τ m S) : TestBudget τ t r m S := by
  classical
  generalize hc : (∑ i, (S i).card) = n
  induction n using Nat.strong_induction_on generalizing m S with
  | ind n ih =>
    by_cases h : ∃ i, S i = ∅
    · obtain ⟨i,hi⟩ := h
      refine ⟨∅,Nat.zero_le _, fun μ _ hz _ => LinearMap.ext fun p => ?_⟩
      simpa [split,hi] using hz i p
    push Not at h
    by_cases h' : ∃ i, 1 < (S i).card
    · obtain ⟨i,hi⟩ := h'
      obtain ⟨a,ha⟩ := (h i)
      have step (b : Finset (Label β)) (hb : b.card < (S i).card) (z : β → ℕ)
          (hz : Bounds τ z (Function.update S i b)) : TestBudget τ t r z (Function.update S i b) := by
        refine ih _ ?_ z _ hz rfl
        rw [← hc]
        apply sum_lt_sum _ ⟨i,mem_univ _, by simpa using hb⟩
        intro k _
        by_cases hk : k = i
        · subst k; simpa using hb.le
        simp [hk]
      apply merge_tests i a ha
      · apply step _ (by simpa using hi)
        intro j
        apply le_trans (occupied_mono _ j) (hm j)
        intro k
        by_cases hk : k = i
        · subst k; simpa using ha
        simp [hk]
      apply step _ (card_erase_lt_of_mem ha)
      intro j
      have ht := hm j
      rw [occupied_split S i a ha] at ht
      dsimp only
      omega
    push Not at h'
    have ht (i : I) : ∃ a, S i = {a} :=
      card_eq_one.mp (le_antisymm (h' i) (card_pos.mpr ((h i))))
    choose a ha using ht
    rw [funext ha] at hm ⊢
    exact linear_tests a hI hm

end AlgebraicLifting.MultiResV8
