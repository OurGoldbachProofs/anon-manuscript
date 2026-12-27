import TutteFlowBoundaryPotentialSystems.TfbWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace LatticeLift

variable {D : Type}

noncomputable def shiftSix (b z : D → ℤ) : D → ℝ :=
  fun i => (b i : ℝ) + 6 * (z i : ℝ)

variable [Fintype D] {K : Matrix D D ℝ}

noncomputable def energy (M : Matrix D D ℝ) (y : D → ℝ) : ℝ :=
  y ⬝ᵥ M.mulVec y

theorem energy_cross (hK : K.PosDef) (y a : D → ℝ) :
    y ⬝ᵥ K.mulVec a = a ⬝ᵥ K.mulVec y := by
  have symm : K.transpose = K :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hK.isHermitian.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symm, dotProduct_comm]

theorem energy_delta (hK : K.PosDef) (y a : D → ℝ) (t : ℝ) :
    energy K (y + t • a) =
      energy K y + 2 * t * (a ⬝ᵥ K.mulVec y) + t ^ 2 * energy K a := by
  simp only [energy, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, energy_cross hK y a]
  ring

theorem energy_nonneg (hK : K.PosDef) (y : D → ℝ) : 0 ≤ energy K y := by
  simpa only [star_trivial, energy] using hK.posSemidef.dotProduct_mulVec_nonneg y

section Coordinates

variable [DecidableEq D]

theorem energy_coordinate (hK : K.PosDef) (y : D → ℝ) (i : D) :
    |2 * y i| ≤ energy K y + energy K (K⁻¹.mulVec (Pi.single i 1)) := by
  let a := K⁻¹.mulVec (Pi.single i 1)
  have ha : K.mulVec a = Pi.single i 1 := by
    unfold a
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit), Matrix.one_mulVec]
  have cross : a ⬝ᵥ K.mulVec y = y i := by
    rw [energy_cross hK, ha, dotProduct_single_one]
  have hp := energy_nonneg hK (y + (1 : ℝ) • a)
  have hn := energy_nonneg hK (y + (-1 : ℝ) • a)
  rw [energy_delta hK, cross] at hp hn
  change |2 * y i| ≤ energy K y + energy K a
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hn]⟩

/-- Compare with two translates by a column of the inverse form.
The sublevel set at the initial lift lies in an explicit integer box. -/
theorem min_energy_shift (hK : K.PosDef) (b : D → ℤ) :
    ∃ z : D → ℤ, ∀ q : D → ℤ, energy K (shiftSix b z) ≤ energy K (shiftSix b q) := by
  let F := fun z => energy K (shiftSix b z)
  let R := fun i => F 0 + energy K (K⁻¹.mulVec (Pi.single i 1))
  let lo := fun i => ⌈(-R i - 2 * (b i : ℝ)) / 12⌉
  let hi := fun i => ⌊(R i - 2 * (b i : ℝ)) / 12⌋
  have box (z : D → ℤ) (hz : F z ≤ F 0) : z ∈ Finset.Icc lo hi := by
    have coord (i : D) : |2 * ((b i : ℝ) + 6 * (z i : ℝ))| ≤ R i :=
      (energy_coordinate hK (shiftSix b z) i).trans (add_le_add_left hz _)
    apply Finset.mem_Icc.mpr
    exact ⟨fun i => Int.ceil_le.mpr (by linarith only [(abs_le.mp (coord i)).1]),
      fun i => Int.le_floor.mpr (by linarith only [(abs_le.mp (coord i)).2])⟩
  obtain ⟨z, _, best⟩ := Finset.exists_min_image (Finset.Icc lo hi) F ⟨0, box 0 le_rfl⟩
  refine ⟨z, fun q => ?_⟩
  rcases le_total (F q) (F 0) with h | h
  · exact best _ (box q h)
  · exact (best 0 (box 0 le_rfl)).trans h

end Coordinates

theorem shift_bound (hK : K.PosDef) (b z : D → ℤ)
    (best : ∀ q, energy K (shiftSix b z) ≤ energy K (shiftSix b q))
    (a : D → ℝ) (integral : ∀ i, ∃ v : ℤ, a i = v) :
    |a ⬝ᵥ K.mulVec (shiftSix b z)| ≤ 3 * energy K a := by
  choose v hv using integral
  have hp := best (z + v)
  have hn := best (z - v)
  have plus : shiftSix b (z + v) = shiftSix b z + (6 : ℝ) • a := by
    funext i
    simp only [shiftSix, Pi.add_apply, Int.cast_add, Pi.smul_apply, smul_eq_mul, hv]
    ring
  have minus : shiftSix b (z - v) = shiftSix b z + (-6 : ℝ) • a := by
    funext i
    simp only [shiftSix, Pi.add_apply, Pi.sub_apply, Int.cast_sub, Pi.smul_apply, smul_eq_mul, hv]
    ring
  rw [plus, energy_delta hK] at hp
  rw [minus, energy_delta hK] at hn
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hn]⟩

end LatticeLift

/-- The row leverage bound gives a real lift of an integral target modulo six.
The shifts by individual rows are legal because all row coordinates are integral. -/
theorem small_lift_of_weights {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (A : Matrix E D ℝ) (w : E → ℝ) (pos : ∀ e, 0 < w e)
    (pd : (A.transpose * Matrix.diagonal w * A).PosDef)
    (δ : ℝ) (bound : ∀ e, w e * dotProduct (A e)
      ((A.transpose * Matrix.diagonal w * A)⁻¹.mulVec (A e)) ≤ 1 / 3 + δ)
    (hA : ∀ e i, ∃ v : ℤ, A e i = v) (b : D → ℤ) :
    ∃ (f : E → ℝ) (z : D → ℤ), (∀ e, |f e| ≤ 1 + 3 * δ) ∧
      A.transpose.mulVec f = (fun i => (b i : ℝ) + 6 * (z i : ℝ)) := by
  let M := A.transpose * Matrix.diagonal w * A
  obtain ⟨z, best⟩ := LatticeLift.min_energy_shift pd.inv b
  let y := LatticeLift.shiftSix b z
  let x := M⁻¹.mulVec y
  refine ⟨(Matrix.diagonal w).mulVec (A.mulVec x), z, ?_, ?_⟩
  · intro e
    rw [Matrix.mulVec_diagonal, abs_mul, abs_of_pos (pos e)]
    have he : |A.mulVec x e| ≤ 3 * LatticeLift.energy M⁻¹ (A e) :=
      LatticeLift.shift_bound pd.inv b z best (A e) (hA e)
    calc
      w e * |A.mulVec x e| ≤ w e * (3 * LatticeLift.energy M⁻¹ (A e)) :=
        mul_le_mul_of_nonneg_left he (pos e).le
      _ = 3 * (w e * LatticeLift.energy M⁻¹ (A e)) := by ring
      _ ≤ 3 * (1 / 3 + δ) := mul_le_mul_of_nonneg_left (bound e) (by norm_num)
      _ = 1 + 3 * δ := by ring
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change M.mulVec (M⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp pd.isUnit), Matrix.one_mulVec]

/-- Integral rows with three disjoint nonsingular bases have lifts of sup norm
at most one plus the reciprocal of the successor of the row count. -/
theorem small_lift {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (A : Matrix E D ℝ) (T : Fin 3 → D → E)
    (inj : Function.Injective (fun p : Fin 3 × D => T p.1 p.2))
    (nonsing : ∀ i, (A.submatrix (T i) id).det ≠ 0)
    (hA : ∀ e i, ∃ v : ℤ, A e i = v) (b : D → ℤ) :
    ∃ (f : E → ℝ) (z : D → ℤ), (∀ e, |f e| ≤ 1 + 1 / ((Fintype.card E : ℝ) + 1)) ∧
      A.transpose.mulVec f = (fun i => (b i : ℝ) + 6 * (z i : ℝ)) := by
  let δ := (1 / ((Fintype.card E : ℝ) + 1)) / 3
  obtain ⟨w, pos, pd, bound⟩ := three_tree_weights A T inj nonsing δ (by unfold δ; positivity)
  have he : 3 * δ = 1 / ((Fintype.card E : ℝ) + 1) := by unfold δ; ring
  rw [← he]
  exact small_lift_of_weights A w pos pd δ bound hA b

end Tfb

