module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallAnyLength

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

variable {k m n b : ℕ}

def TupleSolution (m n : ℕ) (X : Fin k → ℕ) : Prop :=
  (∀ i, 0 < X i) ∧ m * (∏ i, X i) = n * omitted X

/-- A tuple need only take positive integer values where it is applied. -/
def Works (m n : ℕ) (P : Fin k → Polynomial ℚ) : Prop :=
  ∃ X : Fin k → ℕ, (∀ i, (P i).eval (n : ℚ) = (X i : ℚ)) ∧ TupleSolution m n X

def Formula (m : ℕ) (P : Fin k → Polynomial ℚ) : Prop :=
  (m : Polynomial ℚ) * (∏ i, P i) = Polynomial.X * omitted P

theorem tuple_bound {X : Fin k → ℕ} (h : TupleSolution m n X) : m ≤ n * k := by
  have he := congrArg (Nat.castRingHom ℝ) h.2
  rw [map_mul, map_mul, map_prod, map_omitted] at he
  have hx : ∀ i, (1 : ℝ) ≤ (X i : ℝ) := fun i => by exact_mod_cast (h.1 i)
  have hle : (m : ℝ) ≤ (n : ℝ) * (k : ℝ) := upper (Nat.cast_nonneg n) hx he
  exact_mod_cast hle

theorem evaluation (P : Fin k → Polynomial ℚ) (X : Fin k → ℕ)
    (hx : ∀ i, (P i).eval (n : ℚ) = (X i : ℚ)) :
    ((m : Polynomial ℚ) * (∏ i, P i)).eval (n : ℚ) =
      (Polynomial.X * omitted P).eval (n : ℚ) ↔
        m * (∏ i, X i) = n * omitted X := by
  let φ := Polynomial.evalRingHom (n : ℚ)
  have he (i : Fin k) : φ (P i) = (X i : ℚ) := hx i
  have hφ : φ Polynomial.X = (n : ℚ) := Polynomial.eval_X
  have hc : ((omitted X : ℕ) : ℚ) = omitted (fun i => (X i : ℚ)) := map_omitted (Nat.castRingHom ℚ) X
  change φ (_ * _) = φ (_ * _) ↔ _
  simp only [map_mul, map_natCast, map_prod, map_omitted, he, hφ]
  rw [← hc, ← Nat.cast_prod]
  norm_cast

/-- Beyond a fixed threshold a single successful evaluation implies
the polynomial identity. -/
theorem eventually_formula (m : ℕ) (P : Fin k → Polynomial ℚ) :
    ∃ B : ℕ, ∀ n > B, Works m n P → Formula m P := by
  by_cases h : Formula m P
  · exact ⟨0, fun _ _ _ => h⟩
  have hne : (m : Polynomial ℚ) * (∏ i, P i) - Polynomial.X * omitted P ≠ 0 :=
    sub_ne_zero.mpr h
  obtain ⟨z, hz⟩ := ((Polynomial.eventually_eval_ne_zero_cofinite hne).filter_mono
    Filter.atTop_le_cofinite).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := exists_nat_ge z
  refine ⟨B, fun n hn hw => ?_⟩
  obtain ⟨X, hX, _, he⟩ := hw
  have hnz := hz (n : ℚ) (hB.trans (Nat.cast_le.mpr hn.le))
  rw [Polynomial.eval_sub, sub_ne_zero] at hnz
  exact (hnz ((evaluation P X hX).mpr he)).elim

theorem real_formula {P : Fin k → Polynomial ℚ} (h : Formula m P) (t : ℝ) :
    (m : ℝ) * (∏ i, ((P i).map (Rat.castHom ℝ)).eval t) =
      t * omitted (fun i => ((P i).map (Rat.castHom ℝ)).eval t) := by
  let φ := Polynomial.eval₂RingHom (Rat.castHom ℝ) t
  have he := congrArg φ h
  have hφ : φ Polynomial.X = t := Polynomial.eval₂_X _ _
  have hF (i : Fin k) : φ (P i) = ((P i).map (Rat.castHom ℝ)).eval t :=
    (Polynomial.eval_map _ _).symm
  simp only [map_mul, map_natCast, map_prod, map_omitted, hφ, hF] at he
  exact he

/-- Descent along the real interval from a successful argument to any
smaller positive argument. -/
theorem sign_descent {P : Fin k → Polynomial ℚ} (hm : 0 < m)
    (h : Formula m P) (hw : Works m n P) (hb : 0 < b) (hle : b ≤ n) :
    ∀ i, 0 < (P i).eval (b : ℚ) := by
  obtain ⟨X, hX, hx, _⟩ := hw
  let F (i : Fin k) (t : ℝ) := ((P i).map (Rat.castHom ℝ)).eval t
  have hF (i : Fin k) (a : ℕ) : F i a = (((P i).eval (a : ℚ) : ℚ) : ℝ) := by
    have he := Polynomial.eval_map_apply (p := P i) (Rat.castHom ℝ) (a : ℚ)
    change F i ((a : ℚ) : ℝ) = _ at he
    rw [Rat.cast_natCast] at he
    exact he
  have hy (i : Fin k) : 0 < F i n := by
    rw [hF, hX, Rat.cast_natCast]
    exact Nat.cast_pos.mpr (hx i)
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hz : ∀ i, 0 < F i b := by
    apply propagate (Nat.cast_pos.mpr hm) hb' (Nat.cast_le.mpr hle)
      (fun i => Polynomial.continuous _) hy
    intro t ht hpos i
    exact ht.1.trans (lower (hb'.le.trans ht.1) hpos (real_formula h t) i)
  intro i
  have hi := hz i
  rw [hF] at hi
  exact Rat.cast_pos.mp hi

end Ese.Wall
