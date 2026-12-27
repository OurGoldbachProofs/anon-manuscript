module
public import QuarticAndSexticTwistsMordell.QstThreeDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

theorem threePhi_kernel_split {k y : F} (hk : k ≠ 0) (hy : y ^ 2 = k) :
    Nat.card (threePhiHom hk).ker = 3 := by
  have h : (threeModel k).Nonsingular 0 y := threeSmooth hk (by rw [hy]; ring)
  let P := Point.some 0 y h
  have he : (threePhiHom hk).ker = AddSubgroup.zmultiples P := by
    apply le_antisymm
    · intro Q hQ
      change threePhi hk Q = 0 at hQ
      rcases (threePhi_kernel hk Q).mp hQ with h₀ | ⟨z, hz, _, h'⟩
      · rw [h₀]; exact AddSubgroup.zero_mem _
      rw [h']
      rcases (Point.X_eq_iff (h₁ := hz) (h₂ := h)).mp rfl with h₁ | h₂
      · rw [h₁]; exact AddSubgroup.mem_zmultiples P
      · rw [h₂]; exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples P)
    · apply AddSubgroup.zmultiples_le.mpr
      change threePhi hk P = 0
      exact (threePhi_kernel hk P).mpr (.inr ⟨y, h, hy, rfl⟩)
  rw [he, Nat.card_zmultiples]
  exact addOrderOf_eq_prime ((threeTorsion_field hk h).mpr (.inl ⟨rfl, hy⟩))
    (Point.some_ne_zero h)

theorem threePhi_geometric_card [IsAlgClosed F] {k : F} (hk : k ≠ 0) :
    Nat.card (threePhiHom hk).ker = 3 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  exact threePhi_kernel_split hk hy

theorem threePhi_kernel_nonsplit {k : F} (hk : k ≠ 0) (hs : ¬ ∃ y, y ^ 2 = k) :
    (threePhiHom hk).ker = ⊥ := by
  apply le_bot_iff.mp
  intro P hP
  change P = 0
  by_contra he
  exact hs ((threePhi_nonzero_kernel hk).mp ⟨P, he, hP⟩)

theorem threeTwo_nonsplit : (threePhiHom (by norm_num : (2 : ℚ) ≠ 0)).ker = ⊥ := by
  apply threePhi_kernel_nonsplit
  rintro ⟨y, hy⟩
  have hv := congrArg (padicValRat 2) hy
  rw [padicValRat.pow, sValTwo] at hv
  omega

theorem threeTwo_distinct : (∃ x : ℚ, x ^ 3 = -4 * (2 : ℚ)) ∧ ¬ ∃ x : ℚ, x ^ 3 = -2 := by
  refine ⟨⟨-2, by norm_num⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hv := congrArg (padicValRat 2) hx
  rw [padicValRat.pow, padicValRat.neg, sValTwo] at hv
  omega

end QuarticAndSexticTwistsMordell

