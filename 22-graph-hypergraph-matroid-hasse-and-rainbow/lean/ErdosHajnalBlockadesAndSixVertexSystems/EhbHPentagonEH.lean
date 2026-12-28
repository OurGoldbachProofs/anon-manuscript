import ErdosHajnalBlockadesAndSixVertexSystems.EhbHPentagon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- A density reduction at one fixed scale suffices. Its cost need not be evaluated. -/
def ReducesPentagon (C : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    InducedFree (SimpleGraph.cycleGraph 5) G →
    ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ X : Finset V,
      Fintype.card V ≤ C * X.card ∧ SparseRows F X X 16777216

theorem pentagon_reduction : ∃ C, 0 < C ∧ ReducesPentagon C := by
  refine ⟨2 * treeCost (Fintype.card (Fin 5)) 27 (2*27),
    Nat.mul_pos (by decide) (treeCost_pos _ _ _), ?_⟩
  intro V inst G hf
  obtain ⟨F,hF,T,_,hc,h⟩ := rodl_integral hf Finset.univ (k := 27) (r := 16777216)
    (by decide) (by decide) (by decide)
  rw [Finset.card_univ] at hc
  exact ⟨F,hF,T,hc,h⟩

theorem pentagon_product {C : ℕ} {τ : ℝ} (hc : 1 ≤ (C : ℝ)) (red : ReducesPentagon C)
    (ht : 0 < τ) (hu : τ ≤ 1/4) (hb : (16*(C : ℝ))^τ ≤ 2)
    (n : ℕ) : ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ G : SimpleGraph V, InducedFree (SimpleGraph.cycleGraph 5) G →
        (n : ℝ)^τ ≤ (G.cliqueNum : ℝ) * G.indepNum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V inst hV G hf
    subst n
    by_cases hs : Fintype.card V ≤ 1
    · apply le_trans _ (hom_product_lower G)
      have b := small_order_power G hs 1
      rw [pow_one] at b
      apply le_trans _ (Nat.cast_le.mpr b)
      rcases Nat.eq_zero_or_pos (Fintype.card V) with a|a
      · rw [a, Nat.cast_zero, Real.zero_rpow ht.ne']
      · rw [show Fintype.card V = 1 by omega, Nat.cast_one, Real.one_rpow]
    obtain ⟨F,hF,X,hX,rows⟩ := red G hf
    have hfF : InducedFree (SimpleGraph.cycleGraph 5) F := by
      rcases hF with rfl | rfl
      · exact hf
      · exact pentagon_free_dual hf
    have hp : (G.cliqueNum : ℝ) * G.indepNum = (F.cliqueNum : ℝ) * F.indepNum := by
      rcases hF with rfl|rfl
      · rfl
      · rw [SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl, mul_comm]
    rw [hp]
    by_contra! bad
    have tw : (2:ℝ) ≤ (homNum F : ℝ) := by
      exact_mod_cast (show 2 ≤ homNum F from homNum_two F (lt_of_not_ge hs))
    have hx : (Fintype.card V : ℝ) ≤ (C:ℝ)*X.card := by exact_mod_cast hX
    obtain ⟨hr,hp',gap⟩ := big_sparse_scale (by positivity) hc hx ht hu hb
      (tw.trans (hom_product_lower F)) bad
    apply gap.not_ge
    apply sparse_peel ht (by linarith only [hu]) hr hfF (local_pentagon_bound ih hfF)
    rintro m hm ⟨a,ha,hma⟩
    exact peel_budget (by exact_mod_cast Nat.succ_le_of_lt hm)
      (by exact_mod_cast (Nat.mul_le_mul_left _ hma).trans (rows a ha).le) ht hu hp'

/-- The single induced pentagon has the Erdős–Hajnal property. -/
theorem pentagon_eh : HasEH (SimpleGraph.cycleGraph 5) := by
  obtain ⟨C,hc,red⟩ := pentagon_reduction
  have hc' : 1 ≤ (C:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hc
  obtain ⟨τ,ht,hu,hb⟩ := small_critical_exponent C hc'
  refine ⟨τ / 2, ehWith_iff_num.mpr ⟨by positivity, ?_⟩⟩
  intro V inst G hf
  have h := pentagon_product hc' red ht hu hb _ V rfl G hf
  have ha : G.cliqueNum ≤ homNum G := (homNum_eq G).symm ▸ le_max_left _ _
  have hb' : G.indepNum ≤ homNum G := (homNum_eq G).symm ▸ le_max_right _ _
  have sq := h.trans (mul_le_mul (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb')
    (by positivity) (by positivity))
  rw [show τ = τ/2 + τ/2 by ring, Real.rpow_add' (by positivity) (by linarith only [ht])] at sq
  nlinarith only [sq, Nat.cast_nonneg (α := ℝ) (homNum G)]

end Ehb
