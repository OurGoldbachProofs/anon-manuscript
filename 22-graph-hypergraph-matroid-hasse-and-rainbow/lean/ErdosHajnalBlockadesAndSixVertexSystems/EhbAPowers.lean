import ErdosHajnalBlockadesAndSixVertexSystems.EhbABase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V W : Type} {H : SimpleGraph U} {J : SimpleGraph W} {k : ℕ} {c : ℝ}

/-- A polynomial order bound. With positive degree it is exactly the
unit-constant Erdős–Hajnal property for the reciprocal exponent. -/
def PolynomialEH (H : SimpleGraph U) (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), InducedFree H G →
    Fintype.card V ≤ homNum G ^ k

theorem ehWith_iff_num : HasEHWith H c ↔ 0 < c ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), InducedFree H G →
      (Fintype.card V : ℝ) ^ c ≤ homNum G := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro V inst G hf
    obtain ⟨s, hs, hcard⟩ := ehWith_finite h G hf
    exact hcard.trans (Nat.cast_le.mpr (homogeneous_bound hs))
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun n G hf => ?_⟩
    obtain ⟨s, hs, he⟩ := homNum_attained G
    exact ⟨s, hs, by simpa only [Fintype.card_fin, he] using h G hf⟩

theorem reciprocal_iff_order {n r : ℕ} (hk : 0 < k) :
    (n : ℝ) ^ (k : ℝ)⁻¹ ≤ r ↔ n ≤ r ^ k := by
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem ehWith_iff_polynomial (hk : 0 < k) :
    HasEHWith H (k : ℝ)⁻¹ ↔ PolynomialEH H k := by
  rw [ehWith_iff_num, and_iff_right (by positivity : 0 < (k : ℝ)⁻¹)]
  simp only [PolynomialEH, reciprocal_iff_order hk]

theorem polynomial_of_with (h : HasEHWith H c) (hk : 0 < k) (he : c⁻¹ ≤ k) :
    PolynomialEH H k := by
  intro V inst G hf
  by_cases hz : Fintype.card V = 0
  · simp [hz]
  have he' := (inv_le_comm₀ (by positivity : 0 < (k : ℝ)) h.1).mpr he
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  exact (reciprocal_iff_order hk).mp <|
    (Real.rpow_le_rpow_of_exponent_le hn he').trans ((ehWith_iff_num.mp h).2 G hf)

theorem eh_iff_polynomial : HasEH H ↔ ∃ k : ℕ, 0 < k ∧ PolynomialEH H k := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
    have hk' : 0 < k := Nat.cast_pos.mp ((inv_pos.mpr h.1).trans hk)
    exact ⟨k, hk', polynomial_of_with h hk' hk.le⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨_, (ehWith_iff_polynomial hk).mpr h⟩

theorem polynomial_mono (e : SimpleGraph.Embedding H J) (h : PolynomialEH J k) :
    PolynomialEH H k :=
  fun G hf => h G (inducedFree_enlarge hf e)

theorem homNum_pair [Finite V] (G : SimpleGraph V) {x y : V} (h : x ≠ y) :
    2 ≤ homNum G := by
  classical
  have hp : Homogeneous G {x,y} := by
    rw [Homogeneous, Finset.coe_pair, Set.pairwise_pair, Set.pairwise_pair]
    by_cases he : G.Adj x y
    · exact Or.inl (fun _ => ⟨he, he.symm⟩)
    · have hn := (G.compl_adj x y).mpr ⟨h, he⟩
      exact Or.inr (fun _ => ⟨hn, hn.symm⟩)
  simpa only [Finset.card_pair h] using homogeneous_bound hp

theorem homNum_two [Fintype V] (G : SimpleGraph V) (h : 1 < Fintype.card V) :
    1 < homNum G := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff_nontrivial.mp h
  exact homNum_pair G hxy

theorem small_order_power [Fintype V] (G : SimpleGraph V) (h : Fintype.card V ≤ 1)
    (k : ℕ) : Fintype.card V ≤ homNum G ^ k := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hz | hp
  · simp [hz]
  let _ := Fintype.card_pos_iff.mp hp
  have hg : 0 < homNum G := lt_of_lt_of_le
    (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite) (le_max_left _ _)
  exact h.trans (Nat.pow_pos hg)

theorem copy_when_large [Fintype V] {G : SimpleGraph V} (h : PolynomialEH H k)
    (hn : homNum G ^ k < Fintype.card V) : Nonempty (SimpleGraph.Embedding H G) :=
  Classical.byContradiction (fun hf => hn.not_ge (h G hf))

end Ehb
