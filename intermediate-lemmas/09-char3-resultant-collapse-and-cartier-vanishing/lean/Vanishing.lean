import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Algebra.Field.ZMod

open Polynomial
noncomputable section
namespace Slot
variable {p M : ℕ} [Fact p.Prime]

theorem cartierCoeff (Q : (ZMod p)[X]) (i : ℕ) (hi : p ∣ i+1) :
    (derivative Q).coeff i = 0 := by
  rw [coeff_derivative, ← Nat.cast_add_one, (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hi,
    mul_zero]

def family (M : ℕ) (α : (ZMod p)[X]) : (MvPolynomial (Fin M) (ZMod p))[X] :=
  (∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)) + α.map MvPolynomial.C

def short (x : Fin M → ZMod p) : (ZMod p)[X] :=
  ∑ i : Fin M, C (x i) * X ^ (i : ℕ)

theorem familyDegree (α : (ZMod p)[X]) (j : ℕ) :
    ((family M α).coeff j).totalDegree ≤ 1 := by
  rw [family, coeff_add, finsetSum_coeff, coeff_map]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le _ (by simp)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  rw [coeff_C_mul, coeff_X_pow]
  split <;> simp

theorem resultantDegree (α q : (ZMod p)[X]) (m r : ℕ) :
    (resultant (family M α) (q.map MvPolynomial.C) m r).totalDegree ≤ r := by
  rw [resultant, Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  rw [Fin.sum_univ_add]
  have he : (∑ _ : Fin m, (0 : ℕ)) + (∑ _ : Fin r, (1 : ℕ)) = r := by simp
  refine le_trans ?_ he.le
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i _
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split <;> simp [coeff_map]
  · apply Finset.sum_le_sum
    intro i _
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · exact familyDegree _ _
    · simp

/-- Fixed first degree m, normally max (M-1) α.natDegree. -/
theorem vanishing (α q : (ZMod p)[X]) (m : ℕ) (hr : q.natDegree < (p-1)*M) :
    ∑ x : Fin M → ZMod p, resultant (short x + α) q m q.natDegree = 0 := by
  have h := MvPolynomial.sum_eval_eq_zero
    (resultant (family M α) (q.map MvPolynomial.C) m q.natDegree)
    ((resultantDegree _ _ _ _).trans_lt (by simpa [ZMod.card] using hr))
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro x _
  rw [← resultant_map_map]
  have he (f : (ZMod p)[X]) : (f.map MvPolynomial.C).map (MvPolynomial.eval x) = f := by
    rw [Polynomial.map_map, show (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id _ by
      ext; simp, Polynomial.map_id]
  rw [family, Polynomial.map_add, Polynomial.map_sum, he, he]
  have hx (i : Fin M) :
      (C (MvPolynomial.X i) * X ^ (i : ℕ)).map (MvPolynomial.eval x) =
        C (x i) * X ^ (i : ℕ) := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      MvPolynomial.eval_X]
  exact congrArg (fun z => resultant (z + α) q m q.natDegree)
    (Finset.sum_congr rfl fun i _ => (hx i).symm)

theorem shortDegree (x : Fin M → ZMod p) : (short x).natDegree ≤ M-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C, natDegree_X_pow]
  lia

theorem actualVanishing (α q : (ZMod p)[X]) (hr : q.natDegree < (p-1)*M)
    (h : (M = 1 ∨ M ≤ α.natDegree) ∨
      (-1)^q.natDegree * q.leadingCoeff = 1) :
    ∑ x : Fin M → ZMod p, resultant (short x + α) q = 0 := by
  let m := max (M-1) α.natDegree
  refine Eq.trans (Finset.sum_congr rfl ?_) (vanishing α q m hr)
  intro x _
  have hs := shortDegree x
  have hd : (short x + α).natDegree ≤ m :=
    (natDegree_add_le _ _).trans (max_le_max hs le_rfl)
  rcases h with hM | hl
  · have he : (short x + α).natDegree = m := by
      unfold m
      rw [max_eq_right (show M-1 ≤ α.natDegree by lia)]
      by_cases he : α.natDegree = 0
      · unfold m at hd
        lia
      exact natDegree_add_eq_right_of_natDegree_lt (by lia)
    rw [he]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
    rw [hk, resultant_add_left_deg _ _ _ _ _ le_rfl, pow_mul, coeff_natDegree, ← mul_pow,
      hl, one_pow, one_mul]

theorem cartierOne (α Q : (ZMod p)[X]) (hr : (derivative Q).natDegree < p) :
    ∑ x : Fin 1 → ZMod p, resultant (short x + α) (derivative Q) = 0 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  apply actualVanishing
  · by_contra! hn
    have he : (derivative Q).natDegree + 1 = p := by lia
    have hz := cartierCoeff Q (derivative Q).natDegree (by rw [he])
    rw [coeff_natDegree, leadingCoeff_eq_zero] at hz
    rw [hz, natDegree_zero] at he
    lia
  · exact Or.inl (Or.inl rfl)

def interval (p M : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact Finset.univ.image (short (p := p) (M := M))

theorem shortCoeff (x : Fin M → ZMod p) (i : Fin M) :
    (short x).coeff i = x i := by
  rw [short, finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ h
  rw [coeff_C_mul_X_pow, ite_eq_right (fun e => h (Fin.ext e.symm))]

theorem intervalSpec (hm : 0 < M) (q : (ZMod p)[X]) :
    q ∈ interval p M ↔ q.natDegree < M := by
  classical
  simp only [interval, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x,rfl⟩
    exact lt_of_le_of_lt (shortDegree x) (by lia)
  · intro h
    refine ⟨fun i => q.coeff i, ?_⟩
    ext i
    by_cases hi : i < M
    · exact shortCoeff _ ⟨i,hi⟩
    rw [coeff_eq_zero_of_natDegree_lt ((shortDegree _).trans_lt (by lia)),
      coeff_eq_zero_of_natDegree_lt (by lia)]

theorem intervalVanishing (α q : (ZMod p)[X]) (hr : q.natDegree < (p-1)*M)
    (h : (M = 1 ∨ M ≤ α.natDegree) ∨ (-1)^q.natDegree * q.leadingCoeff = 1) :
    ∑ A ∈ interval p M, resultant (A + α) q = 0 := by
  classical
  have hi : Function.Injective (short (p := p) (M := M)) := by
    intro x y he
    funext i
    rw [← shortCoeff x i, ← shortCoeff y i, he]
  rw [interval, Finset.sum_image hi.injOn]
  exact actualVanishing α q hr h

end Slot
