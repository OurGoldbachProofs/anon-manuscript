module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallContinuity
public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallLeading

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

variable {k : ℕ}

theorem map_omitted {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (f : Fin k → A) :
    φ (omitted f) = omitted (fun i => φ (f i)) := by
  simp only [omitted, map_sum, map_prod]

/-- Integer polynomials, evaluated on the entire real half-line. -/
theorem real_identity {m q b : ℕ} {P : Fin k → Polynomial ℤ}
    (h : (m : Polynomial ℤ) * (∏ i, P i) = progression q b * omitted P) (t : ℝ) :
    (m : ℝ) * (∏ i, ((P i).map (Int.castRingHom ℝ)).eval t) =
      ((q : ℝ) * t + b) * omitted (fun i => ((P i).map (Int.castRingHom ℝ)).eval t) := by
  let φ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) t
  have he := congrArg φ h
  have hφ : φ (progression q b) = (q : ℝ) * t + b := by
    change Polynomial.eval₂ (Int.castRingHom ℝ) t (progression q b) = _
    rw [progression, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.eval₂_C]
    change ((q : ℤ) : ℝ) * t + ((b : ℤ) : ℝ) = _
    push_cast
    rfl
  have hF (i : Fin k) : φ (P i) = ((P i).map (Int.castRingHom ℝ)).eval t :=
    (Polynomial.eval_map _ _).symm
  simp only [map_mul, map_natCast, map_prod, map_omitted, hφ, hF] at he
  exact he

/-- The arbitrary-length extension of the second polynomial obstruction
proposed by Schinzel (2000) after Theorem 2. -/
theorem schinzel_any {m q b : ℕ} (hb : 0 < b) (hm : b * k < m)
    (P : Fin k → Polynomial ℤ) (hP : ∀ i, 0 < (P i).leadingCoeff) :
    (m : Polynomial ℤ) * (∏ i, P i) ≠ progression q b * omitted P := by
  intro h
  let F (i : Fin k) (t : ℝ) := ((P i).map (Int.castRingHom ℝ)).eval t
  have hB : ∀ i : Fin k, ∃ B : ℕ, ∀ n > B, 0 < F i n := by
    intro i
    obtain ⟨B, hB⟩ := eventually_natural (P i) (hP i)
    refine ⟨B, fun n hn => ?_⟩
    obtain ⟨x, hx, he, _⟩ := hB n hn
    have hv := Polynomial.eval_map_apply (p := P i) (Int.castRingHom ℝ) (n : ℤ)
    rw [he] at hv
    change ((P i).map (Int.castRingHom ℝ)).eval ((n : ℤ) : ℝ) = ((x : ℤ) : ℝ) at hv
    rw [Int.cast_natCast, Int.cast_natCast] at hv
    unfold F
    rw [hv]
    exact Nat.cast_pos.mpr hx
  choose B hB using hB
  let y := Finset.univ.sup B + 1
  have hy (i : Fin k) : 0 < F i y :=
    hB i y (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hz : ∀ i, 0 < F i 0 := by
    apply propagate hm' hb' (Nat.cast_nonneg y) (fun i => Polynomial.continuous _) hy
    intro t ht hpos i
    have ht' : (b : ℝ) ≤ (q : ℝ) * t + b :=
      le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht.1)
    exact ht'.trans (lower (hb'.le.trans ht') hpos (real_identity h t) i)
  have hone (i : Fin k) : 1 ≤ F i 0 := by
    have hv := Polynomial.eval_map_apply (p := P i) (Int.castRingHom ℝ) (0 : ℤ)
    change ((P i).map (Int.castRingHom ℝ)).eval ((0 : ℤ) : ℝ) =
      (((P i).eval 0 : ℤ) : ℝ) at hv
    rw [Int.cast_zero] at hv
    have hx : 0 < (P i).eval (0 : ℤ) := Int.cast_pos.mp
      (by rw [← hv]; exact hz i : 0 < (((P i).eval (0 : ℤ) : ℤ) : ℝ))
    change 1 ≤ ((P i).map (Int.castRingHom ℝ)).eval 0
    rw [hv]
    exact_mod_cast (show 1 ≤ (P i).eval (0 : ℤ) by omega)
  have hzero := real_identity h 0
  rw [mul_zero, zero_add] at hzero
  have hle := upper hb'.le hone hzero
  exact hm.not_ge (by exact_mod_cast hle)

end Ese.Wall
