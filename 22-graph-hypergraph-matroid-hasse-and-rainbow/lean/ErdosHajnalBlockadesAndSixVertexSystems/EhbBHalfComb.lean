import ErdosHajnalBlockadesAndSixVertexSystems.EhbBGyarfasStep
import ErdosHajnalBlockadesAndSixVertexSystems.EhbBIteration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- A half-comb consists of independent tips together with disjoint teeth.
Each tip sees its own tooth and misses every later tooth. -/
def HalfComb (G : SimpleGraph V) (S : Finset V) (p : ℝ) (L : List (V × Finset V)) : Prop :=
  (∀ b ∈ L, b.1 ∈ S ∧ b.2 ⊆ S ∧ p ≤ b.2.card ∧ ∀ z ∈ b.2, G.Adj b.1 z) ∧
    L.Pairwise fun a b => Disjoint a.2 b.2 ∧ a.1 ∉ b.2 ∧ b.1 ∉ a.2 ∧
      Gᶜ.Adj a.1 b.1 ∧ ∀ z ∈ b.2, Gᶜ.Adj a.1 z

/-- Greedy deletion of a closed neighborhood per step, with the loss
charged to the original order. -/
theorem halfComb_greedy {G : SimpleGraph V} {S : Finset V} {y z : ℝ}
    (hs : SparseAt G S y) (hz : 0 ≤ z)
    (h : ∀ A ⊆ S, (S.card : ℝ) ≤ 2*A.card → ¬ SparseAt G A z)
    (k : ℕ) {A : Finset V} (ha : A ⊆ S)
    (hb : (S.card : ℝ) + (k:ℝ) * (2 * (y*S.card + 1)) ≤ 2*A.card) :
    ∃ L, L.length = k ∧ HalfComb G A (z*S.card/2) L := by
  induction k generalizing A with
  | zero => exact ⟨[],rfl,by simp [HalfComb]⟩
  | succ k ih =>
    push_cast at hb
    have hnonneg : 0 ≤ y*S.card + 1 := by
      by_cases e : S = ∅
      · simp [e]
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr e
      have h' := hs x hx
      linarith [Nat.cast_nonneg (α := ℝ) (rowIn G x S).card]
    have hA : (S.card : ℝ) ≤ 2*A.card := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hnonneg]
    have h' := h A ha hA
    unfold SparseAt at h'
    push Not at h'
    obtain ⟨x,hx,hdeg⟩ := h'
    have loss : (A.card : ℝ) ≤ (farSide G x A).card + (rowIn G x A).card + 1 := by
      exact_mod_cast farSide_card G x A
    have hfree := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (rowIn_mono G x ha))
    have hB : farSide G x A ⊆ A := fun _ e => (farSide_spec.mp e).1
    obtain ⟨L,hl,hL,sep⟩ := ih (hB.trans ha) (by linarith [hs x (ha hx)])
    refine ⟨(x,rowIn G x A) :: L,by rw [List.length_cons,hl],?_,List.Pairwise.cons ?_ sep⟩
    · intro b e
      rcases List.mem_cons.mp e with e'|e'
      · subst b
        refine ⟨hx,fun _ hy => (rowIn_spec.mp hy).1,?_,fun _ hy => (rowIn_spec.mp hy).2⟩
        change z*S.card/2 ≤ ((rowIn G x A).card : ℝ)
        linarith [mul_le_mul_of_nonneg_left hA hz]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hL _ e'
      exact ⟨hB h₁,h₂.trans hB,h₃,h₄⟩
    · intro b e
      obtain ⟨h₁,h₂,_⟩ := hL b e
      have far : ∀ u ∈ farSide G x A, Gᶜ.Adj x u := fun _ m => (farSide_spec.mp m).2
      have miss : ∀ u ∈ farSide G x A, u ∉ rowIn G x A := fun _ m h₁' =>
        ((SimpleGraph.compl_adj _ _ _).mp (far _ m)).2 (rowIn_spec.mp h₁').2
      exact ⟨Finset.disjoint_left.mpr (fun _ m n => miss _ (h₂ n) m),
        fun m => (far _ (h₂ m)).ne rfl,miss _ h₁,far _ h₁,fun _ m => far _ (h₂ m)⟩

theorem sparsify_or_halfComb {G : SimpleGraph V} {S : Finset V} {y z : ℝ}
    (hs : SparseAt G S y) (hz : 0 ≤ z) (k : ℕ)
    (hb : (k:ℝ) * (2 * (y*S.card + 1)) ≤ S.card) :
    (∃ A ⊆ S, (S.card : ℝ) ≤ 2*A.card ∧ SparseAt G A z) ∨
      (∃ L, L.length = k ∧ HalfComb G S (z*S.card/2) L) := by
  by_cases h : ∃ A ⊆ S, (S.card : ℝ) ≤ 2*A.card ∧ SparseAt G A z
  · exact Or.inl h
  push Not at h
  exact Or.inr (halfComb_greedy hs hz h k (Finset.Subset.refl S) (by linarith))

end Ehb
