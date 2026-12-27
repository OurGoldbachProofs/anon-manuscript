import ListEdgeColoringPfaffianAndBurnsideSystems.LecTailSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Tail

variable {E Z : Type} [Fintype E]

theorem moment (P : MvPolynomial E (MvPolynomial Z ℚ)) (s : Z →₀ ℕ) (c : ℚ)
    (h : MvPolynomial.constantCoeff P = MvPolynomial.monomial s c) (d : ℕ) :
    ∃ F : Polynomial ℚ, ∀ r ≥ Fintype.card E,
      ((P ^ (d+r)).coeff (Sign.squarefree E)).coeff (r • s) =
      c ^ (r-Fintype.card E) * F.eval ((d+r : ℕ) : ℚ) := by
  let t := Sign.squarefree E
  let N := d + Fintype.card E
  let a := MvPolynomial.monomial s c
  let Q := P - MvPolynomial.C a
  let f (i : ℕ) := (((Q ^ i).coeff t) * a ^ (N-i)).coeff (Fintype.card E • s)
  refine ⟨interpolant N f, fun r hr => ?_⟩
  have ht : (Sign.squarefree E).degree ≤ N := by rw [squarefree_degree]; unfold N; omega
  rw [truncate P a h _ ht (show N ≤ d+r from Nat.add_le_add_left hr d),
    MvPolynomial.coeff_sum, evaluate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have he : d + r - i = N-i + (r-Fintype.card E) := by unfold N at *; omega
  have hs : r • s = (Fintype.card E) • s + (r-Fintype.card E) • s := by
    rw [← add_smul,Nat.add_sub_of_le hr]
  rw [he,pow_add,← mul_assoc,hs]
  change (((Q ^ i).coeff t * a ^ (N-i) * (MvPolynomial.monomial s c) ^ (r-Fintype.card E)) *
    (↑((d+r).choose i) : MvPolynomial Z ℚ)).coeff _ = _
  rw [show (↑((d+r).choose i) : MvPolynomial Z ℚ) =
      MvPolynomial.C (((d+r).choose i : ℕ) : ℚ) by rw [map_natCast],
    mul_comm _ (MvPolynomial.C _),MvPolynomial.coeff_C_mul,
    MvPolynomial.monomial_pow (e := r-Fintype.card E),MvPolynomial.coeff_mul_monomial]
  unfold f
  ring

theorem cofinite (P : MvPolynomial E (MvPolynomial Z ℚ)) (s : Z →₀ ℕ) {c : ℚ}
    (hc : c ≠ 0) (h : MvPolynomial.constantCoeff P = MvPolynomial.monomial s c) (d : ℕ)
    (seed : ∀ N : ℕ, ∃ r > N, ((P ^ (d+r)).coeff (Sign.squarefree E)).coeff (r • s) ≠ 0) :
    ∃ N : ℕ, ∀ r > N, ((P ^ (d+r)).coeff (Sign.squarefree E)).coeff (r • s) ≠ 0 := by
  obtain ⟨F,hF⟩ := moment P s c h d
  obtain ⟨r,hr,he⟩ := seed (Fintype.card E)
  have hne : F ≠ 0 := by
    intro hz
    rw [hF _ hr.le,hz,Polynomial.eval_zero,mul_zero] at he
    exact he rfl
  obtain ⟨a,ha⟩ := tail_unit hne
  refine ⟨a + Fintype.card E, fun k hk => ?_⟩
  rw [hF _ (by omega)]
  exact mul_ne_zero (pow_ne_zero _ hc) (ha _ (by omega))

end Tail

end Lec
