import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {d : ℕ} {E : Type} [Fintype E]

def node (i : Fin d) : ℚ := i.val

theorem node_inj : Function.Injective (node (d := d)) := by
  intro a b h
  exact Fin.ext (Nat.cast_injective (R := ℚ) h)

def wt (i : Fin d) : ℚ :=
  (∏ j ∈ Finset.univ.erase i, (node i - node j))⁻¹

theorem wt_ne_zero (i : Fin d) : wt i ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr fun e => (Finset.mem_erase.mp h).1 (node_inj e).symm)

theorem moments {k : ℕ} (hk : k < d) :
    (∑ i : Fin d, node i ^ k * wt i) = if d - 1 = k then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (P := (Polynomial.X ^ k : Polynomial ℚ))
    (s := Finset.univ) (node_inj (d := d)).injOn (by simpa using hk)
  simpa [Polynomial.coeff_X_pow, div_eq_mul_inv, wt] using h.symm

def profile (E : Type) [Fintype E] (d : ℕ) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => d - 1)

@[simp] theorem profile_apply (e : E) : profile E d e = d - 1 := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ => d - 1)) e

theorem profile_degree : (profile E d).degree = Fintype.card E * (d - 1) := by
  simp [Finsupp.degree_eq_sum]

variable [DecidableEq E]

theorem grid_moment (hd : 0 < d) (a : E →₀ ℕ) (ha : a.degree ≤ (profile E d).degree) :
    (∏ e, ∑ i : Fin d, node i ^ a e * wt i) =
      if profile E d = a then (1 : ℚ) else 0 := by
  split
  next h =>
    subst a
    simp [moments (show d - 1 < d by omega)]
  next h =>
    have h' : ∃ e, a e < d - 1 := by
      by_contra! hn
      have hle : profile E d ≤ a := fun e => by simpa using hn e
      exact (not_lt_of_ge ha) (Finsupp.degree_strictMono (lt_of_le_of_ne hle h))
    obtain ⟨e, he⟩ := h'
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    rw [moments (by omega : a e < d), ite_eq_right he.ne']

theorem grid_monomial (hd : 0 < d) (a : E →₀ ℕ) (r : ℚ)
    (ha : a.degree ≤ (profile E d).degree) :
    (MvPolynomial.monomial a r).coeff (profile E d) =
      ∑ c : E → Fin d, MvPolynomial.eval (node ∘ c) (MvPolynomial.monomial a r) *
        ∏ e, wt (c e) := by
  rw [MvPolynomial.coeff_monomial]
  calc
    _ = r * (∏ e, ∑ i : Fin d, node i ^ a e * wt i) := by
      rw [grid_moment hd a ha]
      split <;> simp_all [eq_comm]
    _ = _ := by
      rw [Fintype.prod_sum (κ := fun _ : E => Fin d) (fun e i => node i ^ a e * wt i),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
        Finset.prod_mul_distrib, mul_assoc]
      rfl

/-- Uniform-grid quantitative Nullstellensatz, valid at the total degree boundary. -/
theorem grid_coeff (hd : 0 < d) (p : MvPolynomial E ℚ)
    (hp : p.totalDegree ≤ (profile E d).degree) :
    p.coeff (profile E d) =
      ∑ c : E → Fin d, MvPolynomial.eval (node ∘ c) p * ∏ e, wt (c e) := by
  conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.coeff_sum]
  conv_rhs => rw [MvPolynomial.as_sum p]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (E → Fin d)))]
  exact Finset.sum_congr rfl fun a h =>
    grid_monomial hd _ _ (le_trans (MvPolynomial.le_totalDegree h) hp)

end Lec.Sign

