import LogRankSignedRectangleAndTensorSystems.LrsSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- The three chains 000 < 001 < 011 < 111, 010 < 110, and 100 < 101.
def cubeChain (w : Fin 3 → Bool) : Fin 3 :=
  if w 1 && !w 2 then 1 else if w 0 && !w 1 then 2 else 0

theorem cube_chain_comparable :
    ∀ u v : Fin 3 → Bool, cubeChain u = cubeChain v →
      (∀ i, u i = true → v i = true) ∨ (∀ i, v i = true → u i = true) := by
  decide +kernel

variable {X Y : Type} {M : Matrix X Y ℝ}

theorem signed_bit_mono {a : Set X} {b : Set Y} {s : ℝ} (hs : s = 1 ∨ s = -1)
    {x z : X} (hx : (x ∈ a ↔ s = 1) → (z ∈ a ↔ s = 1)) (y : Y) :
    s * tile a b x y ≤ s * tile a b z y := by
  by_cases hy : y ∈ b
  · rw [tile_apply, tile_apply, bit_of_mem hy, mul_one, mul_one]
    rcases hs with rfl|rfl <;> by_cases h1 : x ∈ a <;> by_cases h2 : z ∈ a <;>
      simp [bit, Set.indicator, h1, h2] at hx ⊢
    linarith only [hx]
  · simp only [tile_apply, bit_of_notMem hy, mul_zero, le_refl]

-- Reversing each negative coordinate turns the signed row encoding
-- into an order-preserving map from the cube to the space of rows.
theorem signed_row_antichain [Fintype X] (hb : Binary M) (hx : 4 ≤ Fintype.card X)
    (hp : ∀ x z, x ≠ z → ∃ y, M z y < M x y) : 4 ≤ srr M := by
  classical
  by_contra! bad
  obtain ⟨a,b,s,hs,e⟩ := srr_spec hb
  let code (x : X) (i : Fin 3) := if h : i.val < srr M then
    decide (x ∈ a ⟨i.val,h⟩ ↔ s ⟨i.val,h⟩ = 1) else false
  have reflects (x z : X) (h : ∀ i, code x i = true → code z i = true) : x = z := by
    by_contra ne
    obtain ⟨y,hy⟩ := hp x z ne
    apply (not_le_of_gt hy)
    have eq (p : X) : M p y = ∑ i, s i * tile (a i) (b i) p y := by
      exact (congrArg (fun N : Matrix X Y ℝ => N p y) e).trans
        (by simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul])
    rw [eq x, eq z]
    apply Finset.sum_le_sum
    intro i _
    apply signed_bit_mono (hs i)
    have hk := h ⟨i.val,by omega⟩
    simpa [code, i.isLt] using hk
  have hi : Function.Injective (fun x => cubeChain (code x)) := by
    intro x z he
    rcases cube_chain_comparable (code x) (code z) he with hl|hr
    · exact reflects x z hl
    · exact (reflects z x hr).symm
  have ht := hx.trans (Fintype.card_le_of_injective _ hi)
  simp at ht

end LogRankSignedRectangleAndTensorSystems
