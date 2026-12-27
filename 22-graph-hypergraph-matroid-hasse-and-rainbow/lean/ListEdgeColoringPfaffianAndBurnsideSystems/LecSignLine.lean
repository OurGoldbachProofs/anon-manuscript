import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign



variable {V E : Type} {d : ℕ}

abbrev Flags (E V : Type) (d : ℕ) := (E × Bool) ≃ (V × Fin d)

variable (I : Flags E V d)

/-- An ordering of the incidences at every vertex. -/
def port (v : V) (i : Fin d) : E := (I.symm (v,i)).1

def adjacent (e f : E) : Prop :=
  e ≠ f ∧ ∃ (v : V) (i j : Fin d), port I v i = e ∧ port I v j = f

def Proper (c : E → Fin d) : Prop := ∀ v, Function.Injective (c ∘ port I v)

/-- Each factor for ports i < j is oriented from j to i.
Parallel edges contribute once at each common vertex. -/
def linePoly [Fintype V] : MvPolynomial E ℚ :=
  ∏ v : V, (Matrix.vandermonde (fun i => MvPolynomial.X (port I v i) :
    Fin d → MvPolynomial E ℚ)).det

theorem pair_count (d : ℕ) :
    (∑ i : Fin d, (Finset.univ.filter (fun j => j > i)).card) * 2 = d * (d - 1) := by
  have hc (j : Fin d) : (Finset.univ.filter (fun i => j > i)).card = j.val := by
    rw [show Finset.univ.filter (fun i => j > i) = Finset.Iio j from by ext; simp]
    exact Fin.card_Iio j
  have he (s : Finset (Fin d)) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  simp_rw [he, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_filter, ← he, hc]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]

theorem vd_degree (q : Fin d → E) :
    (Matrix.vandermonde (fun i => MvPolynomial.X (q i) :
      Fin d → MvPolynomial E ℚ)).det.totalDegree ≤
        ∑ i : Fin d, (Finset.univ.filter (fun j => j > i)).card := by
  rw [Matrix.det_vandermonde]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  rw [show Finset.univ.filter (fun j => j > i) = Finset.Ioi i from by ext; simp]
  calc
    _ ≤ ∑ _j ∈ Finset.Ioi i, 1 := by
      refine Finset.sum_le_sum fun j _ => (MvPolynomial.totalDegree_sub _ _).trans ?_
      simp
    _ = _ := by simp

variable [Fintype V]

theorem line_eval (x : E → ℚ) :
    (MvPolynomial.eval x) (linePoly I) =
      ∏ v, (Matrix.vandermonde (x ∘ port I v)).det := by
  simp [linePoly, Matrix.det_vandermonde]

theorem line_vanish (x : E → ℚ) (v : V)
    (h : ¬ Function.Injective (x ∘ port I v)) :
    MvPolynomial.eval x (linePoly I) = 0 := by
  rw [line_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ v) (by
    by_contra hn
    exact h (Matrix.det_vandermonde_ne_zero_iff.mp hn))

theorem conflict_vanish (x : E → ℚ) (e f : E) (h : adjacent I e f) (he : x e = x f) :
    MvPolynomial.eval x (linePoly I) = 0 := by
  obtain ⟨hne,v,i,j,rfl,rfl⟩ := h
  exact line_vanish I x v fun hi => hne (congrArg _ (hi he))

variable [Fintype E]

include I in
theorem flag_count : Fintype.card E * 2 = Fintype.card V * d := by
  simpa using Fintype.card_congr I

theorem line_degree : (linePoly I).totalDegree ≤ (profile E d).degree := by
  rw [profile_degree]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun v _ => vd_degree (port I v)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
  rw [mul_assoc, pair_count, ← mul_assoc, ← flag_count I, mul_right_comm]

end Lec.Sign

