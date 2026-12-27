module
public import EffectiveModularCurvesAndIsogenies.LevelFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
def Growth (n m u v c : ℕ) : Prop :=
  n ≤ m ∧ u ≤ c ∧ v ≤ c ∧ n * c^2 ≤ m^2

theorem local_cusp_square {p e : ℕ} (he : 0 < e) :
    p^e * cuspFactor p e ^ 2 ≤ indexFactor p e ^ 2 := by
  unfold cuspFactor indexFactor
  let k := (e-1) / 2
  rcases (show e = 2*k+1 ∨ e = 2*k+2 by unfold k; omega) with h | h
  · rw [show e/2=k by omega, show (e-1)/2=k by rfl, show e-1=2*k by omega, h,
      pow_succ, pow_mul']
    have hp : 4*p ≤ (p+1)^2 := by nlinarith [sq_nonneg ((p : ℤ)-1)]
    convert Nat.mul_le_mul_left ((p^k)^4) hp using 1 <;> ring
  · rw [show e/2=k+1 by omega, show (e-1)/2=k by rfl, show e-1=2*k+1 by omega, h,
      pow_add, pow_succ, pow_succ, pow_mul']
    exact le_of_eq (by ring)

theorem local_growth {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Growth (p^e) (indexFactor p e) (ellipticFactor 2 rootsTwo p e)
      (ellipticFactor 3 rootsThree p e) (cuspFactor p e) := by
  have pc : 2 ≤ cuspFactor p e := add_le_add
    (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
  refine ⟨?_, ?_, ?_, local_cusp_square he⟩
  · unfold indexFactor
    rw [mul_add, ← pow_succ, Nat.sub_add_cancel he]
    omega
  · unfold ellipticFactor rootsTwo
    split_ifs <;> omega
  · unfold ellipticFactor rootsThree
    split_ifs <;> omega

theorem global_growth (n : ℕ) (hn : 0 < n) :
    Growth n (psi n) (nuTwo n) (nuThree n) (cusp n) := by
  unfold psi nuTwo nuThree cusp
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [assemble_one, Growth]
  | prime_pow p e hp he =>
    simp only [assemble_power _ hp he]
    exact local_growth hp he
  | coprime a b ha hb h ia ib =>
    simp only [assemble_mul _ (by omega : a ≠ 0) (by omega : b ≠ 0) h]
    obtain ⟨am,au,av,ac⟩ := ia (by omega)
    obtain ⟨bm,bu,bv,bc⟩ := ib (by omega)
    refine ⟨Nat.mul_le_mul am bm, Nat.mul_le_mul au bu, Nat.mul_le_mul av bv, ?_⟩
    rw [mul_pow, mul_pow, mul_mul_mul_comm]
    exact Nat.mul_le_mul ac bc

theorem index_ge (n : ℕ) (hn : 0 < n) : n ≤ psi n := (global_growth n hn).1

def correction (n : ℕ) := 3 * nuTwo n + 4 * nuThree n + 6 * cusp n

theorem beyond_window (n : ℕ) (hn : 195 < n) :
    correction n + 12 < psi n := by
  obtain ⟨hm, hu, hv, hc⟩ := global_growth n (by omega)
  have h : (14*cusp n)^2 ≤ psi n ^ 2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (by omega : 14^2 ≤ n)).trans hc
  have hh := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  unfold correction
  omega

#print axioms local_cusp_square
#print axioms local_growth
#print axioms global_growth
#print axioms index_ge
#print axioms beyond_window
end EffectiveModularCurvesAndIsogenies
