import Char2Symplectic.Observation
import Char2Symplectic.ColumnStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Polynomial Module Network

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- No moment assumption is needed: reduce the orbit recurrence modulo
the characteristic polynomial, then compare degrees. -/
theorem lowNumerator (T : End K V) (N : V →ₗ[K] K[X]) (d : K[X]) (v : V)
    (step : ∀ u, d ∣ N (T u) - X*N u) (small : ∀ u, (N u).natDegree < d.natDegree)
    (c : K) (input : N v = C c) (P : K[X]) (low : P.natDegree < d.natDegree) :
    N ((aeval T P) v) = C c * P := by
  have powers (i : ℕ) (hi : i < d.natDegree) : N ((T ^ i) v) = C c * X^i := by
    have dvd := orbitDivisibility T N d v step i
    rw [input,mul_comm (X ^ i)] at dvd
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt dvd
    apply (natDegree_sub_le ..).trans_lt
    refine max_lt (small _) ((natDegree_C_mul_le ..).trans_lt ?_)
    rwa [natDegree_X_pow]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow,Finset.mul_sum]
  rw [aeval_eq_sum_range,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have bound : i < d.natDegree := lt_of_le_of_lt
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) low
  rw [LinearMap.smul_apply,map_smul,powers i bound,smul_eq_C_mul]
  ring

variable [FiniteDimensional K V]

/-- Recover a propagated input directly from its polynomial numerator.
The degree bound and recurrence hold on the full ambient space. -/
theorem columnLift (T : End K V) (N : V →ₗ[K] K[X]) (d : K[X]) (v u : V)
    (hd : d.natDegree = finrank K V) (step : ∀ x, d ∣ N (T x) - X*N x)
    (small : ∀ x, (N x).natDegree < d.natDegree)
    (c k : K) (nc : c ≠ 0) (nk : k ≠ 0) (input : N v = C c)
    (P : K[X]) (low : P.natDegree < d.natDegree) (out : N u = C k * P) :
    (aeval T P) v = (c/k) • u := by
  have cop : IsCoprime d (N v) := by
    rw [input]
    refine ⟨0,C c⁻¹,?_⟩
    rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ nc,map_one]
  exact vectorTransfer N (coprimeObservation T N d v step cop hd)
    _ _ P c k nk out (lowNumerator T N d v step small c input P low)

omit [FiniteDimensional K V] in
theorem closeFactor [CharP K 2] (T : End K V) (v u : V) (P Q g : K[X])
    (c k : K) (nc : c ≠ 0) (nk : k ≠ 0)
    (lifted : (aeval T P) v = (c/k) • u)
    (ann : aeval T (Q*P+C c*g) = 0) :
    (aeval T Q) u = k • (aeval T g) v := by
  rw [map_add,map_mul,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul] at ann
  have h := LinearMap.congr_fun ann v
  rw [LinearMap.add_apply,mul_apply_eq_comp,LinearMap.smul_apply,LinearMap.zero_apply,
      lifted,map_smul] at h
  apply smul_right_injective _ (div_ne_zero nc nk)
  dsimp only
  rw [smul_smul,div_mul_cancel₀ _ nk]
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg,← neg_smul,show -c = c from neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero c)]
  exact h

/-- The three vector identities follow with no injectivity premise. -/
theorem threeTransfers [CharP K 2] (T : End K V) (N : V →ₗ[K] K[X])
    (d X₀ Y Z g : K[X]) (v r s : V) (c k l : K)
    (nc : c ≠ 0) (nk : k ≠ 0) (nl : l ≠ 0)
    (hd : d.natDegree = finrank K V) (step : ∀ x, d ∣ N (T x) - X*N x)
    (small : ∀ x, (N x).natDegree < d.natDegree)
    (input : N v = C c) (er : N r = C k * Y) (es : N s = C l * (Z*Y))
    (lo : Y.natDegree < d.natDegree) (hi : (Z*Y).natDegree < d.natDegree)
    (eq : d = X₀*(Z*Y)+C c*g) (ann : aeval T d = 0) :
    (aeval T Y) v = (c/k) • r ∧
    (aeval T Z) r = (k/l) • s ∧
    (aeval T X₀) s = l • (aeval T g) v := by
  have a := columnLift T N d v r hd step small c k nc nk input Y lo er
  have b := columnLift T N d v s hd step small c l nc nl input (Z*Y) hi es
  refine ⟨a,?_,closeFactor T v s (Z*Y) X₀ g c l nc nl b (eq ▸ ann)⟩
  have e := consecutiveTransfer (aeval T Z) _ _ r s (c/k) (c/l) (div_ne_zero nc nk) a b
    (by rw [map_mul,mul_apply_eq_comp])
  rwa [show c/l/(c/k) = k/l by field_simp] at e

end Char2Symplectic.Spectrum
