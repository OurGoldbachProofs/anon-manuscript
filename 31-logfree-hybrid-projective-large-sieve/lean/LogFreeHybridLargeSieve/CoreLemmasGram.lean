import LogFreeHybridLargeSieve.CoreLemmas
import LogFreeHybridLargeSieve.Interfaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

def primitive (a b d : ℕ) : ℝ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    letI := Classical.propDecidable
    ∑ χ : DirichletCharacter ℂ d, if χ.IsPrimitive then
      (χ (a : ZMod d) * star (χ (b : ZMod d))).re else 0

theorem gramEntry (H : Conductors) (q a b : ℕ) (hq : 0 < q) (hu : Nat.Coprime (a*b) q) :
    primitive a b q = (entry q (a-b : ℤ).natAbs : ℝ) := by
  let D := (a-b : ℤ).natAbs
  have h : ∀ n > 0, n ∈ {d : ℕ | d ∣ q} → ∑ i ∈ n.divisors, primitive a b i =
      if n ∣ D then (n.totient : ℝ) else 0 :=
    fun n hn hd => H n a b hn (hu.of_dvd_right hd)
  have hi := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {d : ℕ | d ∣ q} (fun _ _ h1 h2 => dvd_trans h1 h2)).mp h q hq (dvd_refl q)
  rw [← hi, Nat.sum_divisorsAntidiagonal' (fun u v =>
    ArithmeticFunction.moebius u • (if v ∣ D then (v.totient : ℝ) else 0))]
  have hs : (q.gcd D).divisors = q.divisors.filter (· ∣ D) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hq.ne', (Nat.gcd_pos_of_pos_left D hq).ne']
  change _ = (entry q D : ℝ)
  simp [entry, hs, Finset.sum_filter]

theorem sumClasses {K : ℕ} [NeZero K] (c : (ZMod K)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ K,
      (∑ a : (ZMod K)ˣ, star (c a) * χ (a : ZMod K)⁻¹) *
      (∑ b : (ZMod K)ˣ, c b * χ b)) =
    (K.totient : ℂ) * ∑ a, star (c a) * c a := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have e (b : (ZMod K)ˣ) :
      (∑ χ : DirichletCharacter ℂ K, star (c a)*χ (a : ZMod K)⁻¹*(c b*χ b)) =
        star (c a)*c b*(if a = b then (K.totient : ℂ) else 0) := by
    have ho := orthogonal _ (b : ZMod K) a.isUnit
    simp only [Units.val_inj] at ho
    rw [← ho, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  simp [mul_comm]
end LogFreeHybridLargeSieve
