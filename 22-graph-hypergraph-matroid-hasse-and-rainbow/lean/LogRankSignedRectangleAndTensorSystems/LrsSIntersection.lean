import LogRankSignedRectangleAndTensorSystems.LrsSShift
import LogRankSignedRectangleAndTensorSystems.LrsSQuasi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {t t' : ℕ}

theorem affine_large (u v : ℝ) (h : Large M t) : Large (affineTable u v M) t := by
  obtain ⟨a,b,w,c,hc⟩ := h
  refine ⟨a,b,w,u + v * c, fun x hx y hy => ?_⟩
  simp only [affineTable, Matrix.of_apply, hc x hx y hy]

theorem large_increase (h : Large M t) (ht : t ≤ t') : Large M t' := by
  obtain ⟨a,b,w,e⟩ := h
  exact ⟨a,b,w.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)),e⟩

-- Indexed families retain multiplicities. The levels may coincide, or lie
-- outside [0,d], in which case at most one level is attained.
def TwoLevelCross : Prop :=
  ∃ k : ℕ, ∀ {U V : Type} [Fintype U] [Fintype V] {d : ℕ}
    (A : U → Finset (Fin d)) (B : V → Finset (Fin d)) (a b : ℕ),
    (∀ x y, (A x ∩ B y).card = a ∨ (A x ∩ B y).card = b) →
    Large (crossTable A B) (polyLogBits k d)

def AdjacentCross : Prop :=
  ∃ k : ℕ, ∀ {U V : Type} [Fintype U] [Fintype V] {d : ℕ}
    (A : U → Finset (Fin d)) (B : V → Finset (Fin d)) (a : ℕ),
    (∀ x y, (A x ∩ B y).card = a ∨ (A x ∩ B y).card = a + 1) →
    Large (crossTable A B) (polyLogBits k d)

theorem rank_implies_cross (h : RankToLarge) : TwoLevelCross := by
  obtain ⟨k,hk⟩ := h
  refine ⟨3*k,?_⟩
  intro U V _ _ d A B a b he
  obtain ⟨N,hb,hr,eq⟩ := cross_normalize A B he
  rw [eq]
  apply affine_large
  apply large_increase (hk N hb)
  apply polyLogBits_scale
  nlinarith only [hr]

theorem cross_implies_adjacent (h : TwoLevelCross) : AdjacentCross := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, fun A B a => hk A B a (a + 1)⟩

theorem adjacent_implies_rank (h : AdjacentCross) : RankToLarge := by
  obtain ⟨k,hk⟩ := h
  refine ⟨3*k,?_⟩
  intro U V _ _ N hb
  obtain ⟨A,B,hc,he⟩ := hls_adjacent_levels hb (srr_spec hb)
  have step := affine_large (-(srr N : ℝ)) 1 (hk A B (srr N) hc)
  rw [← he] at step
  apply large_increase step
  apply polyLogBits_scale
  have bound := (hls_signed_bound hb).trans (hlsCost_poly _)
  linarith only [bound]

theorem hls_cross_equivalence : RankToLarge ↔ TwoLevelCross :=
  ⟨rank_implies_cross, adjacent_implies_rank ∘ cross_implies_adjacent⟩

theorem hls_adjacent_equivalence : RankToLarge ↔ AdjacentCross :=
  ⟨cross_implies_adjacent ∘ rank_implies_cross, adjacent_implies_rank⟩

theorem constant_intersection {d : ℕ} (A : X → Finset (Fin d)) (B : Y → Finset (Fin d))
    (h : Large (crossTable A B) t) :
    ∃ a : Finset X, ∃ b : Finset Y,
      Fintype.card X * Fintype.card Y ≤ 2 ^ t * (a.card * b.card) ∧
      ∃ c : ℕ, ∀ x ∈ a, ∀ y ∈ b, (A x ∩ B y).card = c := by
  obtain ⟨a,b,hw,c,hc⟩ := h
  refine ⟨a,b,hw,?_⟩
  by_cases ha : a.Nonempty
  · obtain ⟨x,hx⟩ := ha
    by_cases hb : b.Nonempty
    · obtain ⟨y,hy⟩ := hb
      refine ⟨(A x ∩ B y).card, fun i hi j hj => ?_⟩
      exact Nat.cast_injective (R := ℝ) ((hc i hi j hj).trans (hc x hx y hy).symm)
    · exact ⟨0,fun _ _ j hj => False.elim (hb ⟨j,hj⟩)⟩
  · exact ⟨0, fun i hi => False.elim (ha ⟨i,hi⟩)⟩

end LogRankSignedRectangleAndTensorSystems
