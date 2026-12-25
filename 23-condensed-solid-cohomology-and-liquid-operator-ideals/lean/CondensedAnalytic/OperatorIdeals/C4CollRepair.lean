import CondensedAnalytic.OperatorIdeals.C3Dilute

/-! Correcting the four sparse layers on an eighteen-dimensional parameter space. -/
noncomputable section
open Finset CondensedAnalytic.OperatorIdeals.C3
namespace CondensedAnalytic.OperatorIdeals.Further

theorem sparse_hash {ι : Type} [Fintype ι] [DecidableEq ι] {p j L : ℕ}
    (hp : 3 ≤ p) (hj : 1 ≤ j) (hj' : j ≤ 4) (hn : Fintype.card ι = p^18)
    (hl : p^36 * 3^64 < 2^L) (S : ι → Finset ι)
    (hs : ∀ i, (S i).card ≤ 64*p^(18-3*j)) :
    ∃ f : Fin (p^j) → ι → Fin (p^(18-2*j)), ∀ i k,
      (Finset.univ.filter (fun z : Fin (p^j) × ι =>
        z.2 ∈ S k ∧ z.2 ≠ i ∧ f z.1 z.2 = f z.1 i)).card ≤ L := by
  let g : ι × ι → Fin (p^j) × ι → Fin (p^j) × ι := fun z x => (x.1,z.1)
  let s : ι × ι → Finset (Fin (p^j) × ι) := fun z =>
    univ.filter fun x => x.2 ∈ S z.2 ∧ x.2 ≠ z.1
  have H (z) (i) : g z i ∉ s z := by simp [s,g]
  have hcard (z) : (s z).card ≤ 64 * Fintype.card (Fin (p^(18-2*j))) := by
    have hsub : s z ⊆ univ ×ˢ S z.2 := by
      intro i hi
      exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
    apply (card_le_card hsub).trans
    rw [card_product,card_univ,Fintype.card_fin,Fintype.card_fin]
    apply (Nat.mul_le_mul_left _ (hs z.2)).trans
    rw [mul_left_comm,← pow_add,show j+(18-3*j) = 18-2*j by omega]
  have hL : Fintype.card (ι × ι) * 3^64 < 2^L := by
    rw [Fintype.card_prod,hn,← pow_add]
    exact hl
  have hb : 0 < (Fintype.card (Fin (p^(18-2*j))):ℝ) := by
    rw [Fintype.card_fin,Nat.cast_pow]
    exact pow_pos (by exact_mod_cast (by omega : 0 < p)) _
  obtain ⟨F,hF⟩ := Hash.all_masks hb hL g s H hcard
  refine ⟨fun x y => F (x,y),fun i k => ?_⟩
  simpa only [s,g,filter_filter,and_assoc] using hF (i,k)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}
variable {p j : ℕ}

theorem repair (hp : 3 ≤ p) (hj : 1 ≤ j) (hj' : j ≤ 4)
    (hn : Fintype.card ι = p^18)
    (hl : p^36 * 3^64 < 2^L) (S : ι → Finset ι)
    (hs : ∀ i, (S i).card ≤ 64*p^(18-3*j)) (E : ι → ι → ℝ)
    (hz : ∀ i h, i ∉ S h → E i h = 0)
    (hE : ∀ i h, |E i h| ≤ 54 * (p:ℝ)^j / (p:ℝ)^7) :
    ∃ F : ι → ι → ℝ, HalfCost F (54*(1+L)*(p:ℝ)^29) ∧
      ∀ i h, |F i h - E i h| ≤ 54*(L:ℝ)/(p:ℝ)^7 := by
  obtain ⟨f,hf⟩ := sparse_hash hp hj hj' hn hl S hs
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hm := pow_pos (by omega : 0 < p) j
  obtain ⟨F,hF,herr⟩ := dilute (by positivity) hE hz hm hf
  refine ⟨F,hF.mono ?_,fun i h => (herr i h).trans_eq ?_⟩
  · rw [hn]
    push_cast
    have he : (p:ℝ)^(18-2*j)*(p:ℝ)^j*(p:ℝ)^j = (p:ℝ)^18 := by
      rw [← pow_add,← pow_add,show 18-2*j+j+j=18 by omega]
    field_simp
    linarith only [he]
  push_cast
  field_simp

end CondensedAnalytic.OperatorIdeals.Further
