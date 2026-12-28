import ErdosHajnalBlockadesAndSixVertexSystems.EhbBHalfComb

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- If the iteration stalls, keep the density scale and the precise obstruction
on *all* sufficiently large subsets of the surviving set. -/
theorem sparsification_obstruction {G : SimpleGraph V} {S : Finset V} {x c a t : ℝ}
    (hx : 0 < x) (hxc : x ≤ c) (hc : c < 1) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (start : ∃ A ⊆ S, SparseAt G A c ∧ c^t * S.card ≤ A.card)
    (fail : ¬ ∃ T ⊆ S, SparseAt G T x ∧ x^(2*a*t) * S.card ≤ T.card) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ c ∧ ∃ A ⊆ S, SparseAt G A y ∧
      y^(2*t) * S.card ≤ A.card ∧
      ∀ B ⊆ A, y^(a*t) * A.card ≤ B.card → ¬ SparseAt G B (y^a) := by
  by_contra h
  apply fail
  refine iterative_sparsification hx hxc hc ha ht start ?_
  intro y hy hy' A ha' hs hw
  by_contra hn
  exact h ⟨y,hy,hy',A,ha',hs,hw,fun B hb hq hB => hn ⟨B,hb,hB,hq⟩⟩

/-- From any forbidden graph, either sparsify one color to the requested target,
or extract an independent-tip half-comb at a specified intermediate scale. -/
theorem free_sparsify_or_halfComb [Fintype U] (H : SimpleGraph U)
    {c a : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (ha : 2 ≤ a) :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ (x : ℝ), 0 < x → x ≤ c →
    ∀ (V : Type) (G : SimpleGraph V), InducedFree H G →
    ∀ S : Finset V, ∃ F, (F = G ∨ F = Gᶜ) ∧
      ((∃ T ⊆ S, SparseAt F T x ∧ x^(2*a*t) * S.card ≤ T.card) ∨
       (∃ y : ℝ, x ≤ y ∧ y ≤ c ∧ ∃ A ⊆ S, SparseAt F A y ∧
        y^(2*t) * S.card ≤ A.card ∧
        (∀ B ⊆ A, y^(a*t)*A.card ≤ B.card → ¬ SparseAt F B (y^a)) ∧
        ∀ k : ℕ, (k:ℝ) * (2 * (y*A.card + 1)) ≤ A.card →
          ∃ L, L.length = k ∧ HalfComb F A (y^a*A.card/2) L)) := by
  obtain ⟨δ,hδ,hrod⟩ := rodl H c hc
  have hc₁ : c < 1 := by linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ hc₁
  let t : ℝ := (n:ℝ) + 1
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have hsize : c ^ t ≤ δ := by
    apply le_trans _ hn.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hc hc₁.le (by unfold t; linarith)
  refine ⟨t,ht,?_⟩
  intro x hx hxc V G hf S
  obtain ⟨F,hF,T,ht',hT,hsp⟩ := hrod V G hf S
  have start : ∃ A ⊆ S, SparseAt F A c ∧ c^t * S.card ≤ A.card :=
    ⟨T,ht',fun _ h => (hsp _ h).le,
      (mul_le_mul_of_nonneg_right hsize (by positivity)).trans hT⟩
  refine ⟨F,hF,?_⟩
  by_cases done' : ∃ T ⊆ S, SparseAt F T x ∧ x^(2*a*t) * S.card ≤ T.card
  · exact Or.inl done'
  obtain ⟨y,h₁,h₂,A,hs,sp,w,avoid⟩ :=
    sparsification_obstruction hx hxc hc₁ ha ht start done'
  refine Or.inr ⟨y,h₁,h₂,A,hs,sp,w,avoid,?_⟩
  intro k hk
  have hy := hx.trans_le h₁
  have he : y^(a*t) ≤ 1/2 := by
    have h₃ := Real.rpow_le_rpow_of_exponent_ge hy (h₂.trans hc₁.le)
      (show 1 ≤ a*t by nlinarith)
    rw [Real.rpow_one] at h₃
    exact h₃.trans (h₂.trans hc')
  refine halfComb_greedy sp (Real.rpow_pos_of_pos hy a).le ?_ k (Finset.Subset.refl A) (by linarith)
  intro B hb hw
  exact avoid B hb (by linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) A.card)])

end Ehb
