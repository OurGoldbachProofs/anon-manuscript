import IntegerSumProductAdelicSystems.IspProjection
import IntegerSumProductAdelicSystems.IspMarkedLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

theorem extension_field_slice (input : ThreeSetsBound)
    {F : Type} [Field F] [NumberField F] [DecidableEq F]
    {E : Type*} [Field E] [Algebra F E] [DecidableEq E]
    (d m N : ℕ) (hd : Module.finrank ℚ F ≤ d)
    (hN : towerTwo 9 (10^9 * (m+1)^2 + d) ≤ N)
    (u : E) (hu : u ≠ 0) (X : Finset F) (A B C : Finset E)
    (hx : ∀ a ∈ X, a • u ∈ A)
    (ex : X.Nonempty) (eb : B.Nonempty) (ec : C.Nonempty)
    (zx : (0 : F) ∉ X) (zc : (0 : E) ∉ C)
    (nx : X.card ≤ N) (nb : B.card ≤ N) (nc : C.card ≤ N) :
    (X.card * B.card : ℝ) * (N : ℝ) ^ (-(1 / (m+1) : ℝ)) <
        (Finset.image₂ (· + ·) A B).card ∨
      (X.card * C.card : ℝ) * (N : ℝ) ^ (-(1 / (m+1) : ℝ)) <
        (Finset.image₂ (· * ·) A C).card := by
  obtain ⟨Y,Z,hy,hz,h₀,hs,hp⟩ := scalar_slice_projection u hu X A B C hx zc
  have ey : Y.Nonempty := Finset.card_pos.mp (hy.symm ▸ Finset.card_pos.mpr eb)
  have ez : Z.Nonempty := Finset.card_pos.mp (hz.symm ▸ Finset.card_pos.mpr ec)
  have h := input d m F hd X Y Z N ex ey ez zx h₀ nx (hy.trans_le nb) (hz.trans_le nc) hN
  rw [hy,hz] at h
  exact h.imp (fun h' => lt_of_lt_of_le h' (Nat.cast_le.mpr hs))
    (fun h' => lt_of_lt_of_le h' (Nat.cast_le.mpr hp))

theorem final_average_obstruction {k D : ℕ} {P : MvPolynomial (Fin k) ℚ}
    (hk : 2 ≤ k) (hD : 1 < D) (hv : TruncatedMarkedLines k P)
    {S : Finset ℚ} {x y : ℚ → ℕ} (hs : ReducedFamily S D x y)
    (w : ℚ → ℝ) (b δ K : ℝ) (hb : 0 ≤ b) (hw : ∀ u ∈ S, 0 ≤ w u ∧ w u ≤ b)
    (hm : (∑ u ∈ S, w u) ≤ 1)
    (hl : δ * Real.log D ≤ ∑ u ∈ S, w u * Real.log (contact D x y u))
    (hh : (∑ u ∈ S, w u * Real.log (height x y u)) ≤ K * Real.log D) :
    (k : ℝ) * δ ≤ 1 + K + (P.totalDegree + 1 : ℝ) * b * k := by
  have hd := Nat.zero_lt_of_lt hD
  have hp : 0 < Real.log D := Real.log_pos (by exact_mod_cast hD)
  have hrad : Real.log (rad D) ≤ Real.log D :=
    Real.log_le_log (Nat.cast_pos.mpr (rad_pos D))
      (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D)))
  have hr := (mul_le_mul_of_nonneg_right hm (Real.log_natCast_nonneg (rad D))).trans
    (by rw [one_mul]; exact hrad : 1 * Real.log (rad D) ≤ Real.log D)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = k * (δ * Real.log D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
    _ ≤ _ := weighted_contact hk hd hv hs w b hb hw
    _ ≤ Real.log D + K * Real.log D + (P.totalDegree + 1 : ℝ) * (b * (k * Real.log D)) :=
      add_le_add_left (add_le_add hr hh) _
    _ = _ := by ring

end IntegerSumProductAdelicSystems
