import HassePolynomialMethod.HermiteDivisor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- Taylor series at the indeterminate, in an independent outer variable. -/
def germ (P : R[X]) : R[X][X] := taylor X (P.map C)

theorem germ_coeff (P : R[X]) (j : ℕ) : (germ P).coeff j = hasseDeriv j P := by
  rw [germ,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]

theorem germ_mul (P Q : R[X]) : germ (P * Q) = germ P * germ Q := by
  rw [germ,Polynomial.map_mul,taylor_mul]
  rfl

/-- No reduction after substitution. -/
def J (m : ℕ) (g P : R[X]) : R[X] :=
  ∑ j ∈ range m, g ^ j * hasseDeriv j P

theorem J_add (m : ℕ) (g P Q : R[X]) : J m g (P + Q) = J m g P + J m g Q := by
  simp [J,mul_add,sum_add_distrib]

theorem J_value (k : ℕ) (g P : R[X]) {a : R} (ha : g.eval a = 0) :
    (J (k+1) g P).eval a = P.eval a := by
  simp [J,sum_range_succ',eval_finsetSum,ha]

def Straight (g : R[X]) (m : ℕ) : Prop :=
  X ^ m ∣ germ g - (C g - X)

theorem straight_product {m : ℕ} {g : R[X]} (h : Straight g m) (Q : R[X]) (j : ℕ)
    (hj : j < m) : hasseDeriv j (g * Q) = ((C g - X) * germ Q).coeff j := by
  rw [← germ_coeff,germ_mul,← sub_eq_zero,← coeff_sub,← sub_mul]
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left h (germ Q)) j hj

theorem telescope {k : ℕ} {g : R[X]} (h : Straight g (k+1)) (Q : R[X]) :
    J (k+1) g (g * Q) = g ^ (k+1) * hasseDeriv k Q := by
  induction k with
  | zero => simp [J]
  | succ k ih =>
    have prev : Straight g (k+1) := dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h
    rw [J,sum_range_succ,← J,ih prev,straight_product h _ _ (Nat.lt_succ_self _),
      sub_mul,coeff_sub,coeff_C_mul,coeff_X_mul,germ_coeff,germ_coeff,pow_succ g (k+1)]
    ring

theorem J_collision {k : ℕ} {g : R[X]} (h : Straight g (k+1)) :
    J (k+1) g (g * X ^ k) = g ^ (k+1) := by
  rw [telescope h,← monomial_one_right_eq_X_pow,hasseDeriv_monomial]
  simp

variable [Nontrivial R]

theorem straight_window {k : ℕ} {S : Finset R} (hs : Apart S)
    (h : Straight (nodePoly S) (k+1)) (P : R[X]) (hd : P.natDegree < S.card + k) :
    J (k+1) (nodePoly S) P = 0 ↔ ∀ a ∈ S, P.eval a = 0 := by
  constructor
  · intro hp a ha
    have hn : (nodePoly S).eval a = 0 := (node_test hs _).mp dvd_rfl _ ha
    rw [← J_value k _ P hn,hp,eval_zero]
  · intro hp
    let g := nodePoly S
    have hm : g.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
    have hz := (modByMonic_eq_zero_iff_dvd hm).mpr ((node_test hs P).mpr hp)
    have hq := modByMonic_add_div P g
    rw [hz,zero_add] at hq
    by_cases hk : k = 0
    · subst k
      rw [(modByMonic_eq_self_iff hm).mpr (degree_lt_degree
        (by simpa [g,node_degree] using hd))] at hz
      simp [hz,J]
    have hl : (P /ₘ g).natDegree < k := by
      rw [natDegree_divByMonic _ hm,show g.natDegree = S.card from node_degree S]
      omega
    calc
      _ = J (k+1) g (g * (P /ₘ g)) := by rw [hq]
      _ = 0 := by rw [telescope h,hasseDeriv_eq_zero_of_lt_natDegree _ _ hl,mul_zero]

theorem straight_sharp {k : ℕ} {S : Finset R} (hs : Apart S)
    (h : Straight (nodePoly S) (k+1)) :
    let P := nodePoly S * X ^ k
    P.natDegree = S.card + k ∧ J (k+1) (nodePoly S) P ≠ 0 ∧ ∀ a ∈ S, P.eval a = 0 := by
  have hm : (nodePoly S).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  refine ⟨?_,?_,(node_test hs _).mp (dvd_mul_right _ _)⟩
  · rw [hm.natDegree_mul (monic_X_pow _),node_degree,natDegree_X_pow]
  · rw [J_collision h]
    exact (hm.pow _).ne_zero
end HassePolynomialMethod
