import AlgebraicLifting.MixedVolume.RowDimension

/-! # Injectivity above a common multidegree

A family of surjections along every coordinate gives a nonincreasing
integer-valued quotient dimension. Once the least value is attained,
all later maps in all directions are injective as well.
-/

noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume Module

variable {K E β ι : Type} [Field K] [AddCommGroup E] [Module K E]

theorem quotient_drop {W W' J J' : Submodule K E}
    [FiniteDimensional K W] [FiniteDimensional K W']
    (h : J ≤ W) (h' : J' ≤ W') (u : E →ₗ[K] E)
    (hw : ∀ p ∈ W, u p ∈ W') (hj : ∀ p ∈ J, u p ∈ J') (hs : W' ≤ J' ⊔ W.map u) :
    (finrank K W' - finrank K J' ≤ finrank K W - finrank K J) ∧
    (finrank K W - finrank K J ≤ finrank K W' - finrank K J' →
      ∀ p ∈ W, u p ∈ J' → p ∈ J) := by
  have : FiniteDimensional K J' := Submodule.finiteDimensional_of_le h'
  have he : J' ⊔ W.map u = W' := le_antisymm
    (sup_le h' (Submodule.map_le_iff_le_comap.mpr (fun p hp => hw p hp))) hs
  let T := W ⊓ J'.comap u
  have hJT : J ≤ T := le_inf h (fun p hp => hj p hp)
  have hTW : T ≤ W := inf_le_left
  have : FiniteDimensional K T := Submodule.finiteDimensional_of_le hTW
  have hr := rank_modulo W J' u
  rw [he] at hr
  change finrank K W' + finrank K T = finrank K J' + finrank K W at hr
  have h₁ := Submodule.finrank_mono hJT
  have h₂ := Submodule.finrank_mono hTW
  have h₃ := Submodule.finrank_mono h'
  refine ⟨by omega,?_⟩
  intro hn p hp hq
  have eq := Submodule.eq_of_le_of_finrank_eq hJT (by omega)
  exact eq.ge ⟨hp,hq⟩

theorem dimension_minimum (d : (β →₀ ℕ) → ℕ) (a : β →₀ ℕ)
    (h : ∀ n ≥ a, ∀ j, d (n + step j) ≤ d n) :
    ∃ b ≥ a, ∀ n ≥ b, ∀ j, d n ≤ d (n + step j) := by
  classical
  have he : ∃ k : ℕ, ∃ n ≥ a, d n = k := ⟨_,a,le_rfl,rfl⟩
  obtain ⟨b,hb,heq⟩ := Nat.find_spec he
  have hd (u : β →₀ ℕ) : ∀ x ≥ a, d (x+u) ≤ d x := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      intro x hx
      rw [← add_assoc]
      exact (hv _ (hx.trans le_self_add)).trans (hu _ hx)
    | single i k =>
      intro x hx
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finsupp.single_add, ← add_assoc]
        exact (h _ (hx.trans le_self_add) i).trans ih
  refine ⟨b,hb,?_⟩
  intro n hn j
  have hu : d n ≤ d b := by simpa only [add_tsub_cancel_of_le hn] using hd (n-b) b hb
  exact hu.trans (heq.trans_le (Nat.find_min' he ⟨_,hb.trans (hn.trans le_self_add),rfl⟩))

theorem eventual_injective {A : β → Type*} [∀ j, Nonempty (A j)]
    (W J : (β →₀ ℕ) → Submodule K (MvPolynomial ι K))
    (g : (j : β) → A j → MvPolynomial ι K)
    (hfin : ∀ n, FiniteDimensional K (W n)) (hle : J ≤ W)
    (hw : ∀ j u n, ∀ p ∈ W n, g j u * p ∈ W (n + step j))
    (hj : ∀ j u n, ∀ p ∈ J n, g j u * p ∈ J (n + step j))
    (hs : ∃ a, ∀ j u n, a ≤ n →
      W (n + step j) ≤ J (n + step j) ⊔ (W n).map (LinearMap.mulLeft K (g j u))) :
    ∃ b, ∀ j u n, b ≤ n → ∀ p ∈ W n, g j u * p ∈ J (n + step j) → p ∈ J n := by
  obtain ⟨a,ha⟩ := hs
  let d (n : β →₀ ℕ) := finrank K (W n) - finrank K (J n)
  have h (j) (u : A j) (n : β →₀ ℕ) (hn : a ≤ n) :
      d (n + step j) ≤ d n ∧ (d n ≤ d (n + step j) →
        ∀ p ∈ W n, g j u * p ∈ J (n + step j) → p ∈ J n) :=
    quotient_drop (hle n) (hle (n + step j)) (LinearMap.mulLeft K (g j u))
      (hw j u n) (hj j u n) (ha j u n hn)
  obtain ⟨b,hb,hmin⟩ := dimension_minimum d a
    (fun n hn j => (h j (Classical.arbitrary (A j)) n hn).1)
  exact ⟨b,fun j u n hn => (h j u n (hb.trans hn)).2 (hmin n hn j)⟩

end AlgebraicLifting.Intersection
