module

public import EffectiveRothLehmerAndPisot.StrassmannOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open Filter Topology


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

lemma residue_unit {m : ℤ} (hm : Nat.Coprime m.natAbs p) :
    IsUnit (m : ZMod (p^2)) := by
  have h := (ZMod.isUnit_iff_coprime _ _).mpr (hm.pow_right 2)
  rw [Nat.cast_natAbs] at h
  rcases le_total 0 m with h0 | h0
  · rwa [abs_of_nonneg h0] at h
  · rwa [abs_of_nonpos h0, Int.cast_neg, IsUnit.neg_iff] at h

variable [hp : Fact p.Prime]

lemma strassmann_period (M : Matrix ι ι ℤ) (hM : Nat.Coprime M.det.natAbs p) :
    ∃ e : ℕ, 0 < e ∧ e ≤ Nat.card (Matrix ι ι (ZMod (p^2)))ˣ ∧
      ∃ Z : Matrix ι ι ℤ, M^e = 1 + (p^2 : ℕ) • Z := by
  let ρ := Int.castRingHom (ZMod (p^2))
  have hunit : IsUnit (ρ.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← ρ.map_det]
    exact residue_unit hM
  let e := orderOf hunit.unit
  have he : ρ.mapMatrix (M^e - 1) = 0 := by
    rw [map_sub, map_pow, map_one, ← hunit.unit_spec,
      ← Units.val_pow_eq_pow_val, show hunit.unit ^ e = 1 from pow_orderOf_eq_one _, Units.val_one,
      sub_self]
  have hd (i j : ι) : ((p^2 : ℕ) : ℤ) ∣ (M^e - 1) i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrArg (fun A : Matrix ι ι (ZMod (p^2)) ↦ A i j) he
  choose z hz using hd
  refine ⟨e, orderOf_pos _, orderOf_le_card, Matrix.of z, ?_⟩
  ext i j
  have h := hz i j
  rw [Matrix.sub_apply] at h
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul, ← h, add_sub_cancel]

theorem strassmann_orbit_count {A : Type*} [Ring A] {Y Z : A}
    (hY : Y = 1 + (p^2 : ℕ) • Z) (L : A →+ ℤ) {m : ℕ} (hm : L (Y^m) ≠ 0) :
    {n : ℕ | L (Y^n) = 0}.Finite ∧
      {n : ℕ | L (Y^n) = 0}.ncard ≤ padicValInt p (L (Y^m)) := by
  obtain ⟨d, hd, hi⟩ := strassmann_orbit_index hY L hm
  have ht := orbit_coeff_tends hY L
  obtain ⟨S, hS, hc⟩ := strassmann_closed_disk (newtonPower_tends ht) hi
  have hf : Set.MapsTo (fun n : ℕ ↦ (n : ℚ_[p])) {n : ℕ | L (Y^n) = 0} ↑S := by
    intro n hn
    refine (hS _).mpr ⟨IsUltrametricDist.norm_natCast_le_one _ _, ?_⟩
    rw [newton_interpolation ht, orbitPadic, Int.cast_eq_zero]
    exact hn
  refine ⟨Set.Finite.of_injOn hf Nat.cast_injective.injOn S.finite_toSet, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn _ hf Nat.cast_injective.injOn S.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact hc.trans hd

theorem strassmann_residue_count (M : Matrix ι ι ℤ) (hM : Nat.Coprime M.det.natAbs p)
    (L : Matrix ι ι ℤ →+ ℤ) :
    ∃ e : ℕ, 0 < e ∧ e ≤ Nat.card (Matrix ι ι (ZMod (p^2)))ˣ ∧
      ∀ b m : ℕ, L (M^(b+e*m)) ≠ 0 →
      {n : ℕ | L (M^(b+e*n)) = 0}.Finite ∧
      {n : ℕ | L (M^(b+e*n)) = 0}.ncard ≤ padicValInt p (L (M^(b+e*m))) := by
  obtain ⟨e, he, he', Z, hZ⟩ := strassmann_period M hM
  refine ⟨e, he, he', fun b m hm ↦ ?_⟩
  let G := L.comp (AddMonoidHom.mulLeft (M^b))
  have hG (j : ℕ) : G ((M^e)^j) = L (M^(b+e*j)) := by
    rw [pow_add, pow_mul]
    rfl
  have hn : G ((M^e)^m) ≠ 0 := by rwa [hG]
  simpa only [hG] using strassmann_orbit_count hZ G hn

theorem strassmann_residue_scan (M : Matrix ι ι ℤ) (hM : Nat.Coprime M.det.natAbs p)
    (L : Matrix ι ι ℤ →+ ℤ) :
    ∃ e : ℕ, 0 < e ∧ e ≤ Nat.card (Matrix ι ι (ZMod (p^2)))ˣ ∧
      ∀ b m B : ℕ, L (M^(b+e*m)) ≠ 0 → (∀ n : ℕ, L (M^(b+e*n)) = 0 → n ≤ B) →
      (∀ n, n ∈ strassmannScan (fun j ↦ L (M^(b+e*j)) = 0) B ↔ L (M^(b+e*n)) = 0) ∧
      (strassmannScan (fun j ↦ L (M^(b+e*j)) = 0) B).card ≤
        min (padicValInt p (L (M^(b+e*m)))) (B+1) := by
  obtain ⟨e, he, he', Z, hZ⟩ := strassmann_period M hM
  refine ⟨e, he, he', fun b m B hm hB ↦ ?_⟩
  let G := L.comp (AddMonoidHom.mulLeft (M^b))
  have hG (j : ℕ) : G ((M^e)^j) = L (M^(b+e*j)) := by
    rw [pow_add, pow_mul]
    rfl
  have hn : G ((M^e)^m) ≠ 0 := by rwa [hG]
  have hcap : ∀ n : ℕ, G ((M^e)^n) = 0 → n ≤ B := by simpa only [hG] using hB
  simpa only [hG] using strassmann_orbit_scan hZ G hn B hcap

/-- The degree-one series has a single root at an arbitrary natural number. -/
theorem strassmann_shift_wall (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ a : ℕ → ℚ_[p], Tendsto a atTop (𝓝 0) ∧ StrassmannIndex a 1 ∧
      ∀ n : ℕ, restrictedValue a (n : ℚ_[p]) = 0 ↔ n = m := by
  let a : ℕ → ℚ_[p] := fun i ↦ if i = 0 then -(m : ℚ_[p]) else if i = 1 then 1 else 0
  have he : ∀ j ≥ 2, a j = 0 := by
    intro j hj
    simp [a, show j ≠ 0 by omega, show j ≠ 1 by omega]
  refine ⟨a, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun j hj ↦ (he j hj).symm⟩)
  · constructor
    · simp [a]
    · intro j
      rcases j with _ | _ | j
      · simpa [a] using IsUltrametricDist.norm_natCast_le_one ℚ_[p] m
      · exact le_rfl
      · rw [he _ (by omega), norm_zero]
        exact norm_nonneg _
    · intro j hj
      rw [he j hj]
      simp [a]
  · intro n
    rw [restrictedValue, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, a, neg_add_eq_zero, eq_comm]
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [he j (by omega), zero_mul]

#print axioms residue_unit
#print axioms strassmann_period
#print axioms strassmann_orbit_count
#print axioms strassmann_residue_count
#print axioms strassmann_residue_scan
#print axioms strassmann_shift_wall

end
end EffectiveRothLehmerAndPisot
