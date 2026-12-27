import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- A residue transversal in a local ring is an example. -/
def Apart (S : Finset R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit (a - b)

def divisor (S : Finset R) (w : R → ℕ) : R[X] :=
  ∏ a ∈ S, (X - C a) ^ w a

def nodePoly (S : Finset R) : R[X] := ∏ a ∈ S, (X - C a)

theorem node_power (S : Finset R) (m : ℕ) :
    nodePoly S ^ m = divisor S (fun _ => m) := by
  rw [nodePoly, divisor, prod_pow]

theorem split_linear {a b : R} (hab : IsUnit (a - b)) :
    IsCoprime (X - C a : R[X]) (X - C b) := by
  obtain ⟨c,h⟩ := hab.exists_left_inv
  refine ⟨-C c, C c, ?_⟩
  calc
    _ = C (c * (a - b)) := by rw [map_mul, map_sub]; ring
    _ = 1 := by rw [h, map_one]

theorem jet_dvd (a : R) (m : ℕ) (P : R[X]) :
    (X - C a) ^ m ∣ P ↔ ∀ j < m, (hasseDeriv j P).eval a = 0 := by
  simp_rw [← taylor_coeff, ← X_pow_dvd_iff]
  constructor
  · rintro ⟨Q,rfl⟩
    rw [taylor_mul, taylor_pow, taylor_X_sub_C]
    exact dvd_mul_right _ _
  · rintro ⟨Q,hQ⟩
    refine ⟨taylor (-a) Q, (taylor_injective a) ?_⟩
    rw [taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor, add_neg_cancel, taylor_zero, hQ]

theorem divisor_test {S : Finset R} (h : Apart S) (w : R → ℕ) (P : R[X]) :
    divisor S w ∣ P ↔ ∀ a ∈ S, ∀ j < w a, (hasseDeriv j P).eval a = 0 := by
  simp_rw [← jet_dvd]
  constructor
  · intro hp a ha
    exact dvd_trans (dvd_prod_of_mem (fun x => (X - C x) ^ w x) ha) hp
  · intro hp
    exact Finset.prod_dvd_of_coprime
      (fun a ha b hb ne => (split_linear (h a ha b hb ne)).pow) hp

theorem divisor_monic (S : Finset R) (w : R → ℕ) : (divisor S w).Monic :=
  monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C a).pow _

theorem residue_test {S : Finset R} (h : Apart S) (w : R → ℕ) (P : R[X]) :
    P %ₘ divisor S w = 0 ↔ ∀ a ∈ S, ∀ j < w a, (hasseDeriv j P).eval a = 0 :=
  (modByMonic_eq_zero_iff_dvd (divisor_monic S w)).trans (divisor_test h w P)

theorem node_test {S : Finset R} (h : Apart S) (P : R[X]) :
    nodePoly S ∣ P ↔ ∀ a ∈ S, P.eval a = 0 := by
  simpa [← node_power, Nat.lt_one_iff] using divisor_test h (fun _ => 1) P

theorem apart_field {K : Type*} [Field K] (S : Finset K) : Apart S :=
  fun _ _ _ _ ne => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)

variable [Nontrivial R]

theorem divisor_degree (S : Finset R) (w : R → ℕ) :
    (divisor S w).natDegree = ∑ a ∈ S, w a := by
  rw [divisor, natDegree_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow _)]
  simp [(monic_X_sub_C _).natDegree_pow]

theorem node_degree (S : Finset R) : (nodePoly S).natDegree = S.card := by
  simpa [← node_power] using divisor_degree S (fun _ => 1)

theorem unique_below {S : Finset R} (h : Apart S) (w : R → ℕ) (P : R[X])
    (hd : P.natDegree < ∑ a ∈ S, w a) :
    (∀ a ∈ S, ∀ j < w a, (hasseDeriv j P).eval a = 0) ↔ P = 0 := by
  rw [← residue_test h, (modByMonic_eq_self_iff (divisor_monic S w)).mpr
    (degree_lt_degree (by rwa [divisor_degree]))]

theorem first_blind {S : Finset R} (h : Apart S) (w : R → ℕ) :
    divisor S w ≠ 0 ∧ (divisor S w).natDegree = ∑ a ∈ S, w a ∧
      ∀ a ∈ S, ∀ j < w a, (hasseDeriv j (divisor S w)).eval a = 0 :=
  ⟨(divisor_monic S w).ne_zero, divisor_degree S w, (divisor_test h _ _).mp dvd_rfl⟩
end HassePolynomialMethod
