import HassePolynomialMethod.TaylorWindow
import Mathlib.FieldTheory.Finite.Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]

theorem node_identify {S : Finset K} {P : K[X]} (h : P.Monic)
    (d : P.natDegree ≤ S.card) (v : ∀ a ∈ S, P.eval a = 0) : nodePoly S = P := by
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le _ h ((node_test (apart_field _) _).mpr v)
  · rwa [node_degree]
  · exact monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a

theorem node_frob {S : Finset K} {q : ℕ} (hq : 1 < q) (hs : S.card = q)
    (hf : ∀ a ∈ S, a ^ q = a) : nodePoly S = X ^ q - X := by
  apply node_identify (monic_X_pow_sub (by simpa using hq))
  · rw [natDegree_X_pow_sub_X hq, hs]
  · intro a ha
    simp [hf a ha]

theorem frob_straight {m : ℕ} (hm : m ≤ p ^ e) :
    Straight (X ^ (p ^ e) - X : K[X]) m := by
  unfold Straight germ
  rw [Polynomial.map_sub,Polynomial.map_pow, Polynomial.map_X, map_sub,
    taylor_X_pow,taylor_X,add_pow_char_pow _ _ p e,map_sub,map_pow]
  convert pow_dvd_pow (X : K[X][X]) hm using 1
  ring

/-- No divisibility condition on the truncation length. -/
theorem frob_window {S : Finset K} {k : ℕ} (hq : 1 < p ^ e) (hs : S.card = p ^ e)
    (hf : ∀ a ∈ S, a ^ (p ^ e) = a) (hk : k < p ^ e) (P : K[X])
    (hd : P.natDegree < p ^ e + k) :
    J (k+1) (X ^ (p ^ e) - X) P = 0 ↔ ∀ a ∈ S, P.eval a = 0 := by
  rw [← node_frob hq hs hf]
  exact straight_window (apart_field _) (by rw [node_frob hq hs hf]; exact frob_straight hk)
    P (by rwa [hs])

theorem frob_sharp {S : Finset K} {k : ℕ} (hq : 1 < p ^ e) (hs : S.card = p ^ e)
    (hf : ∀ a ∈ S, a ^ (p ^ e) = a) (hk : k < p ^ e) :
    let G : K[X] := X ^ (p ^ e) - X
    (G * X ^ k).natDegree = p ^ e + k ∧ J (k+1) G (G * X ^ k) ≠ 0 ∧
      ∀ a ∈ S, (G * X ^ k).eval a = 0 := by
  have H := straight_sharp (k := k) (apart_field S)
    (by rw [node_frob hq hs hf]; exact frob_straight hk)
  rwa [node_frob hq hs hf,hs] at H

theorem low_coeff {R : Type*} [CommRing R] (P : R[X]) {m j : ℕ} (hj : j < m) :
    (P %ₘ X ^ m).coeff j = P.coeff j := by
  have ht := congrArg (fun Q : R[X] => Q.coeff j) (modByMonic_add_div P (X ^ m))
  have hz := X_pow_dvd_iff.mp (dvd_mul_right (X ^ m) (P /ₘ X ^ m)) j hj
  simpa only [coeff_add,hz,add_zero] using ht

theorem J_as_cut (P g : K[X]) {m : ℕ} (hm : 0 < m) :
    J m g P = eval g (germ P %ₘ X ^ m) := by
  have hd : (germ P %ₘ X ^ m).natDegree < m := by
    by_cases h : germ P %ₘ X ^ m = 0
    · simpa [h] using hm
    have hlt := degree_modByMonic_lt (germ P) (monic_X_pow m)
    rwa [degree_eq_natDegree h,degree_X_pow,Nat.cast_lt] at hlt
  rw [as_sum_range_C_mul_X_pow' _ hd,eval_finsetSum,J]
  apply sum_congr rfl
  intro j hj
  rw [low_coeff _ (mem_range.mp hj),germ_coeff,eval_mul,eval_C,eval_pow,eval_X,mul_comm]

theorem lift_digit {R : Type*} [CommRing R] (A B U : R) (m u v : ℕ)
    (h : B ^ m = A ^ m + U) : A ^ m ∣ B ^ (m*u+v) - U ^ u * B ^ v := by
  rw [pow_add,pow_mul,h,← sub_mul]
  apply dvd_mul_of_dvd_left
  simpa only [add_sub_cancel_right] using sub_dvd_pow_sub_pow (A ^ m + U) U u

theorem J_digits (u v : ℕ) (hv : v < p ^ e) (g : K[X]) :
    J (p ^ e) g (X ^ (p ^ e * u + v)) = (X ^ (p ^ e)) ^ u * (g + X) ^ v := by
  let B : K[X][X] := X + C X
  let U : K[X][X] := C (X ^ (p ^ e))
  have hp : B ^ (p ^ e) = X ^ (p ^ e) + U := by
    simp only [B,U,map_pow,add_pow_char_pow _ _ p e]
  have hdiv : X ^ (p ^ e) ∣ germ (X ^ (p ^ e * u + v) : K[X]) - U ^ u * B ^ v := by
    rw [germ,Polynomial.map_pow,Polynomial.map_X,taylor_X_pow]
    exact lift_digit X B U _ u v hp
  have hd : (U ^ u * B ^ v).degree < (X ^ (p ^ e) : K[X][X]).degree := by
    apply degree_lt_degree
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    unfold U B
    rw [← map_pow,natDegree_C,natDegree_pow,natDegree_X_add_C,zero_add,mul_one]
    exact hv
  rw [J_as_cut _ _ (by omega),modByMonic_eq_of_dvd_sub (monic_X_pow _) hdiv,
    (modByMonic_eq_self_iff (monic_X_pow _)).mpr hd]
  simp [B,U]

theorem J_reindex {m r : ℕ} (hm : m = p ^ e) (n : ℕ) :
    J m (X ^ (m*r) - X : K[X]) (X ^ n) = (X ^ m) ^ (n / m + r * (n % m)) := by
  subst m
  have hp : 0 < p ^ e := pow_pos (Fact.out : Nat.Prime p).pos _
  have hh := J_digits (n / (p ^ e)) _ (Nat.mod_lt n hp) (X ^ (p ^ e*r) - X : K[X])
  rw [Nat.div_add_mod,sub_add_cancel,pow_mul _ (p ^ e) r,← pow_mul (X ^ (p ^ e) : K[X]) r,← pow_add] at hh
  rw [pow_mul _ (p ^ e) r]
  exact hh
end HassePolynomialMethod
