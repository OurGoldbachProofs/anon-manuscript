import AlgebraicLifting.PolytopeEuler.Shelling

/-! Dehn–Sommerville in all dimensions and the lower bound in every
intermediate degree, including the full second g-inequality. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise
open AlgebraicLifting.PolytopeEuler.Star HStar

variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ}

theorem symmetric_layers (c : Context s o) (B : TopFan s o) (k : ℕ) (hk : k ≤ d) :
    h s k = h s (d-k) := by
  obtain ⟨q,r,hq,hr,he⟩ := directions c B
  rw [shell_coeff c hq k,shell_coeff c hr,Cap.layer,Cap.layer]
  have heq : (B.roof.filter fun x => (B.negative q x).card = k) =
      (B.roof.filter fun x => (B.negative r x).card = d-k) := by
    refine filter_congr fun x hx => ?_
    rw [he x hx,card_sdiff_of_subset (hq.subset hx),c.outer_card hx]
    have hle := card_le_card (hq.subset hx)
    rw [c.outer_card hx] at hle
    omega
  rw [heq]

theorem dehn_sommerville (hs : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    {k : ℕ} (hk : k ≤ d) : h s k = h s (d-k) := by
  by_cases hd : d = 0
  · rw [show d-k = k by omega]
  obtain ⟨o,ho⟩ := hi
  have c : Context s o := ⟨hs,ho,Nat.pos_of_ne_zero hd⟩
  obtain ⟨B⟩ := c.exists_cap
  exact symmetric_layers c B k hk

theorem h_nonneg (hs : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    {k : ℕ} (hk : k ≤ d) : 0 ≤ h s k := by
  by_cases hd : d = 0
  · rw [show k = 0 by omega,h_zero]
    exact zero_le_one
  obtain ⟨o,ho⟩ := hi
  have c : Context s o := ⟨hs,ho,Nat.pos_of_ne_zero hd⟩
  obtain ⟨B⟩ := c.exists_cap
  obtain ⟨q,_,hq,_⟩ := directions c B
  rw [shell_coeff c hq]
  exact Nat.cast_nonneg _

theorem first_step (hs : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    (hd : 0 < d) : h s 0 ≤ h s 1 := by
  have hm : dim s = d := by rw [dim_full hi,finrank_pi,Fintype.card_fin]
  rw [h_zero,h_one hs.reduced (by omega)]
  have := dim_card (nonempty_of_full hi)
  omega

theorem middle_bound (hs : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    {k : ℕ} (hl : 1 ≤ k) (hu : k < d) : h s 1 ≤ h s k := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  obtain ⟨o,ho⟩ := hi
  have c : Context s o := ⟨hs,ho,by omega⟩
  obtain ⟨B⟩ := c.exists_cap
  obtain ⟨q,_,hq,_⟩ := directions c B
  have hm : dim s = n + 2 := by rw [dim_full ⟨_,ho⟩,finrank_pi,Fintype.card_fin]
  rw [h_one hs.reduced (by omega),hm,shell_coeff c hq]
  have he := B.count_layer hq.trans hq.down hl (show k ≤ n+1 by omega)
  rw [show Fintype.card (Index s) = s.card + 1 by simp only [AlgebraicLifting.PolytopeEuler.Star.Index,Fintype.card_option,Fintype.card_coe]] at he
  omega

def g (s : Finset (Fin d → ℝ)) (k : ℕ) : ℤ :=
  if k = 0 then 1 else h s k - h s (k-1)

theorem g_zero (A : Finset (Fin d → ℝ)) : g A 0 = 1 := rfl

theorem g_pos_index {k : ℕ} (hk : 0 < k) : g s k = h s k - h s (k-1) :=
  ite_eq_right hk.ne'

theorem g_two (hs : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    (hd : 4 ≤ d) : 0 ≤ g s 2 :=
  sub_nonneg.mpr (middle_bound hs hi (by decide) (by omega))

theorem increasing_through_five (hs : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    (hd : d ≤ 5) {k : ℕ} (hk : k < d / 2) : h s k ≤ h s (k+1) := by
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · exact first_step hs hi (by omega)
  exact middle_bound hs hi (by decide) (by omega)

end AlgebraicLifting.PolytopeEuler

