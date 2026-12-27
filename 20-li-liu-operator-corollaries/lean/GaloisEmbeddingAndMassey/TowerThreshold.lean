import GaloisEmbeddingAndMassey.TowerVinberg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Tower
noncomputable section

open Module

/-- Here m is one plus the dimension of units modulo p-th powers. -/
def crosses (d m : ℕ) : Prop := 2 ≤ d ∧ 4 * (d+m) ≤ d^2 + 4

theorem threshold (d m : ℕ) :
    crosses d m ↔ 2 + 2 * Real.sqrt (m : ℝ) ≤ d := by
  constructor
  · rintro ⟨hd,hm⟩
    have a : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have b : 4 * ((d : ℝ) + m) ≤ d^2 + 4 := by exact_mod_cast hm
    have h : Real.sqrt (m : ℝ) ≤ (d-2 : ℝ)/2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro h
    have a := Real.sqrt_nonneg (m : ℝ)
    have b : Real.sqrt (m : ℝ) ≤ (d-2 : ℝ)/2 := by linarith
    have c := (Real.sqrt_le_iff.mp b).2
    have g : 4 * ((d : ℝ) + m) ≤ d^2 + 4 := by linarith
    exact ⟨by exact_mod_cast (show (2 : ℝ) ≤ d by linarith), by exact_mod_cast g⟩

theorem thresholds (d : ℕ) :
    (crosses d 1 ↔ 4 ≤ d) ∧ (crosses d 2 ↔ 5 ≤ d) ∧ (crosses d 3 ↔ 6 ≤ d) := by
  unfold crosses
  constructor
  · constructor
    · rintro ⟨_,h⟩
      by_contra!; interval_cases d <;> norm_num at h
    · intro h; exact ⟨by omega, by nlinarith⟩
  constructor
  · constructor
    · rintro ⟨_,h⟩
      by_contra!; interval_cases d <;> norm_num at h
    · intro h; exact ⟨by omega, by nlinarith⟩
  · constructor
    · rintro ⟨_,h⟩
      by_contra!; interval_cases d <;> norm_num at h
    · intro h; exact ⟨by omega, by nlinarith⟩

theorem excludes_finite {d r r₁ r₂ δ : ℕ}
    (bound : RelationBound d r r₁ r₂ δ) (h : crosses d (r₁+r₂+δ)) :
    4*r ≤ d^2 := by
  unfold RelationBound at bound
  unfold crosses at h
  omega

theorem no_finite_algebra {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Nontrivial A] {d r r₁ r₂ δ : ℕ}
    {π : FreeAlgebra K (Fin d) →ₐ[K] A}
    {P : Fin r → Fin d → Fin d → FreeAlgebra K (Fin d)}
    (h : Presentation π P) (bound : RelationBound d r r₁ r₂ δ)
    (hd : crosses d (r₁+r₂+δ)) (N : ℕ) : filtration π N ≠ ⊥ := by
  intro hn
  have hpos : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd.1
  exact (vinberg h hpos hn).not_ge (excludes_finite bound hd)

theorem small_deficiency {d r : ℕ} (hd : 0 < d) (hs : d ≤ 3) (hr : d ≤ r) :
    d^2 < 4*r := by
  interval_cases d <;> omega

theorem rank_separation {t p : ℕ} (ht : 5 ≤ t)
    (h : crosses (2*t-3) p) (l : ¬ crosses (t-1) p) :
    ∀ d : ℕ, 2*t-3 ≤ d → crosses d p ∧ t-1 < d ∧ ¬ crosses (t-1) p := by
  intro d hd
  rw [threshold] at h
  exact ⟨(threshold _ _).mpr (h.trans (Nat.cast_le.mpr hd)),by omega,l⟩

theorem exists_count (p : ℕ) (hp : 3 ≤ p) : ∃ t : ℕ, 5 ≤ t ∧
    crosses (2*t-3) p ∧ ¬ crosses (t-1) p := by
  classical
  have h : ∃ n, crosses n p := ⟨p+5, by unfold crosses; constructor <;> nlinarith⟩
  let t := Nat.find h
  have ht : crosses t p := Nat.find_spec h
  have h5 : 5 ≤ t := by
    by_contra! he
    have h' := ht.2
    interval_cases t <;> omega
  refine ⟨t,h5,?_,Nat.find_min h (show t-1 < t by omega)⟩
  rw [threshold] at ht ⊢
  exact ht.trans (Nat.cast_le.mpr (by omega))

/-- Ordinary p-rank of a sum of cyclic modules of positive lengths a,
written as a sum of the first e layers. -/
def layerRank {m : ℕ} (a : Fin m → ℕ) (e : ℕ) : ℕ := ∑ i, min (a i) e

theorem two_layers {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 0 < a i) {e : ℕ} (he : 2 ≤ e) :
    m + (Finset.univ.filter fun i => 2 ≤ a i).card ≤ layerRank a e := by
  have h : m + (Finset.univ.filter fun i => 2 ≤ a i).card =
      ∑ i, (1 + if 2 ≤ a i then 1 else 0) := by
    simp [Finset.sum_add_distrib]
  rw [h]
  apply Finset.sum_le_sum
  intro i _
  have hv := ha i
  split <;> omega

theorem cubic_layers {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 0 < a i) :
    layerRank a 2 = m + (Finset.univ.filter fun i => 2 ≤ a i).card := by
  have h : (∑ i, (1 + if 2 ≤ a i then 1 else 0)) =
      m + (Finset.univ.filter fun i => 2 ≤ a i).card := by simp [Finset.sum_add_distrib]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  have hv := ha i
  split <;> omega

variable {F : Type} [Field F] {n : ℕ}

/-- Column weights v, diagonal determined by vanishing row sums. -/
def rowMap (v : Fin n → F) : (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun x i := (∑ j, v j * x j) - (∑ j, v j) * x i
  map_add' x y := by ext; simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c x := by ext; simp [mul_sub, Finset.mul_sum, mul_left_comm]

theorem twin_high {v : Fin n → F} (hz : ∑ j, v j = 0) {i : Fin n} (hi : v i ≠ 0) :
    finrank F (rowMap v).range = 1 := by
  have ho : (1 : Fin n → F) ≠ 0 := fun h => one_ne_zero (congrFun h i : (1 : F) = 0)
  have hr : (rowMap v).range = Submodule.span F {(1 : Fin n → F)} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      apply Submodule.mem_span_singleton.mpr
      exact ⟨∑ j, v j * x j, by ext; simp [rowMap, hz]⟩
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = _)
      exact ⟨Pi.single i (v i)⁻¹, by ext; simp [rowMap, hz, Pi.single_apply, mul_ite, hi]⟩
  rw [hr, finrank_span_singleton ho]

theorem twin_low (v : Fin n → F) (hs : ∑ j, v j ≠ 0) :
    finrank F (rowMap v).range + 1 = n := by
  have hn : Nonempty (Fin n) := by
    by_contra! he
    exact hs (by simp)
  have hk : (rowMap v).ker = Submodule.span F {(1 : Fin n → F)} := by
    apply le_antisymm
    · intro x hx
      apply Submodule.mem_span_singleton.mpr
      refine ⟨(∑ j, v j * x j) / ∑ j, v j, ?_⟩
      ext i
      have e := congrFun (LinearMap.mem_ker.mp hx) i
      simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero] at e
      simpa [div_eq_iff hs, mul_comm] using e
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = _)
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext i
      simp [rowMap]
  have h := (rowMap v).finrank_range_add_finrank_ker
  rwa [hk, finrank_span_singleton one_ne_zero, Module.finrank_pi, Fintype.card_fin] at h

theorem change_one {v : Fin n → F} (hz : ∑ j, v j = 0) (i : Fin n) (hi : v i ≠ 0)
    (c : F) (hc : c ≠ 1) :
    finrank F (rowMap v).range = 1 ∧
    finrank F (rowMap (fun j => v j + if j = i then (c-1)*v i else 0)).range + 1 = n := by
  refine ⟨twin_high hz hi,twin_low _ ?_⟩
  simpa [Finset.sum_add_distrib, hz] using mul_ne_zero (sub_ne_zero.mpr hc) hi

end
end GaloisEmbeddingAndMassey.Tower
