module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open Module

variable {g p : ℕ} [Fact p.Prime]

/-- Coordinatewise reduction of the intersection with the integral lattice. -/
def reducedSystem (W : Submodule ℚ_[p] (Fin g → ℚ_[p])) :
    Submodule (ZMod p) (Fin g → ZMod p) :=
  Submodule.span (ZMod p) {z | ∃ v : Fin g → ℤ_[p], (fun j ↦ (v j : ℚ_[p])) ∈ W ∧
    (fun j ↦ PadicInt.toZMod (v j)) = z}

/-- Divide by a coordinate of maximal norm. All coordinates are now
integral and the pivot is exactly one before and after reduction. -/
theorem integralPivot (W : Submodule ℚ_[p] (Fin g → ℚ_[p])) (hw : W ≠ ⊥) :
    ∃ (i : Fin g) (v : Fin g → ℤ_[p]), (fun j ↦ (v j : ℚ_[p])) ∈ W ∧ v i = 1 := by
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖)
    ⟨k, Finset.mem_univ _⟩
  have hpos : 0 < ‖x i‖ := (norm_pos_iff.mpr hk).trans_le (hi k (Finset.mem_univ _))
  have hint (j) : ‖x j / x i‖ ≤ 1 := by
    rw [norm_div, div_le_one hpos]
    exact hi _ (Finset.mem_univ _)
  refine ⟨i, fun j ↦ ⟨x j / x i, hint j⟩, ?_, ?_⟩
  · change (fun j ↦ x j / x i) ∈ W
    simpa [Pi.smul_def, div_eq_mul_inv, mul_comm] using W.smul_mem (x i)⁻¹ hx
  · exact PadicInt.coe_inj.mp (div_self (norm_pos_iff.mp hpos))

/-- A dimension calculation used on both sides of reduction. -/
theorem pivotIncrement {K : Type*} [Field K]
    {V W : Submodule K (Fin g → K)} (hle : V ≤ W)
    {b : Fin g → K} (hb : b ∈ W) (hout : b ∉ V)
    (hspan : W ≤ V ⊔ Submodule.span K {b}) :
    finrank K W = finrank K V + 1 := by
  have hne : b ≠ 0 := fun h ↦ hout (h.symm ▸ V.zero_mem)
  have hlt : V < W := lt_of_le_not_ge hle (fun h ↦ hout (h hb))
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  have hu := Submodule.finrank_mono hspan
  have hd := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span K {b})
  rw [finrank_span_singleton hne] at hd
  omega

def vanishAt {K : Type*} [Field K] (W : Submodule K (Fin g → K)) (i : Fin g) :
    Submodule K (Fin g → K) := W ⊓ LinearMap.ker (LinearMap.proj i)

theorem pivotSource {W : Submodule ℚ_[p] (Fin g → ℚ_[p])}
    {i : Fin g} {v : Fin g → ℤ_[p]} (hv : (fun j ↦ (v j : ℚ_[p])) ∈ W) (hi : v i = 1) :
    finrank ℚ_[p] W = finrank ℚ_[p] (vanishAt W i) + 1 := by
  apply pivotIncrement (show vanishAt W i ≤ W from inf_le_left) hv
  · intro h
    have h0 : (v i : ℚ_[p]) = 0 := h.2
    simp [hi] at h0
  · intro x hx
    let b : Fin g → ℚ_[p] := fun j ↦ v j
    apply Submodule.mem_sup.mpr
    refine ⟨x - x i • b, ⟨W.sub_mem hx (W.smul_mem _ hv), ?_⟩,
      x i • b, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩
    change x i - x i * (v i : ℚ_[p]) = 0
    simp [hi]

theorem pivotReduction {W : Submodule ℚ_[p] (Fin g → ℚ_[p])}
    {i : Fin g} {v : Fin g → ℤ_[p]} (hv : (fun j ↦ (v j : ℚ_[p])) ∈ W) (hi : v i = 1) :
    finrank (ZMod p) (reducedSystem W) =
      finrank (ZMod p) (reducedSystem (vanishAt W i)) + 1 := by
  let b : Fin g → ZMod p := fun j ↦ PadicInt.toZMod (v j)
  have hb : b ∈ reducedSystem W := Submodule.subset_span ⟨v, hv, rfl⟩
  refine pivotIncrement ?_ hb ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨v', hv', rfl⟩
    exact ⟨v', hv'.1, rfl⟩
  · have hzero : reducedSystem (vanishAt W i) ≤ LinearMap.ker (LinearMap.proj i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, rfl⟩
      have hw0 : (w i : ℚ_[p]) = 0 := hw.2
      have hw' : w i = 0 := PadicInt.coe_eq_zero.mp hw0
      change PadicInt.toZMod (w i) = 0
      simp [hw']
    intro h
    have hbi : PadicInt.toZMod (v i) = 0 := hzero h
    simp [hi] at hbi
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    let w := u - u i • v
    have hw : (fun j ↦ (w j : ℚ_[p])) ∈ vanishAt W i := by
      refine ⟨W.sub_mem hu (W.smul_mem (u i : ℚ_[p]) hv), ?_⟩
      change (w i : ℚ_[p]) = 0
      simp [w, hi]
    apply Submodule.mem_sup.mpr
    refine ⟨(fun j ↦ PadicInt.toZMod (w j)), Submodule.subset_span ⟨w, hw, rfl⟩,
      PadicInt.toZMod (u i) • b,
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    funext j
    simp [w, b]

/-- Intersection with the full integral lattice and reduction preserve
the dimension of an arbitrary subspace of p-adic differentials. -/
theorem reductionDimension (W : Submodule ℚ_[p] (Fin g → ℚ_[p])) :
    finrank (ZMod p) (reducedSystem W) = finrank ℚ_[p] W := by
  generalize he : finrank ℚ_[p] W = d
  induction d using Nat.strong_induction_on generalizing W with
  | ind d ih =>
    by_cases hW : W = ⊥
    · rw [← he, hW, finrank_bot]
      apply Submodule.finrank_eq_zero.mpr
      apply le_bot_iff.mp
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      rw [Submodule.mem_bot] at hv
      have hzero (j) : v j = 0 := PadicInt.coe_eq_zero.mp (congrFun hv j)
      change (fun j ↦ PadicInt.toZMod (v j)) ∈ (⊥ : Submodule (ZMod p) _)
      simp [hzero]
      rfl
    obtain ⟨i, v, hv, hi⟩ := integralPivot W hW
    have hd := pivotSource hv hi
    rw [pivotReduction hv hi, ih _ (by omega) (vanishAt W i) rfl]
    omega

#print axioms integralPivot
#print axioms pivotIncrement
#print axioms pivotSource
#print axioms pivotReduction
#print axioms reductionDimension

end
end EffectiveMordellLangAndChabauty
