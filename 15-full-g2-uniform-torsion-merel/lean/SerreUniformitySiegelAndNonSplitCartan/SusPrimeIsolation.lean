import SerreUniformitySiegelAndNonSplitCartan.SusPowerKill
import SerreUniformitySiegelAndNonSplitCartan.SusReductionMaps
import SerreUniformitySiegelAndNonSplitCartan.SusGFrattini
import SerreUniformitySiegelAndNonSplitCartan.SusGPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open scoped MatrixGroups

theorem simultaneousExponent (p : Nat.Primes) (hp : 5 ≤ p.val)
    (k : Nat.Primes → ℕ) (hk : ∀ q, 1 ≤ k q)
    (s : Finset Nat.Primes) (lt : ∀ q ∈ s, q.val < p.val) :
    ∃ n : ℕ, p.val.Coprime n ∧ ∀ q ∈ s, ∀ x : SL(2, ZMod (q.val ^ k q)), x ^ n = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert q s _ ih =>
    obtain ⟨n,hn,kill⟩ := ih (fun i hi => lt i (Finset.mem_insert_of_mem hi))
    obtain ⟨m,hm,zero⟩ := Adelic.smallerExponent hp (lt q (Finset.mem_insert_self _ _)) _ (hk q)
    refine ⟨m * n, hm.mul_right hn, ?_⟩
    intro r hr x
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [pow_mul, zero, one_pow]
    · rw [mul_comm, pow_mul, kill r hr, one_pow]

theorem moduloPower (H : Subgroup IntegralGroup) (p : Nat.Primes) (hp : 5 ≤ p.val)
    (e : ℕ) (he : 1 ≤ e) (N : Subgroup (slice H))
    (surj : ∀ z, ∃ y ∈ N, slProjection H p PadicInt.toZMod y = z) :
    N.map (slProjection H p (PadicInt.toZModPow e)) = ⊤ := by
  apply Adelic.serreFrattini hp he
  intro z
  obtain ⟨y, hy, hz⟩ := surj z
  exact ⟨⟨_, Subgroup.mem_map.mpr ⟨y, hy, rfl⟩⟩, (projectionCompat H p he y).trans hz⟩

theorem isolateAtPower (H : Subgroup IntegralGroup) (p : Nat.Primes) (hp : 5 ≤ p.val)
    (k : Nat.Primes → ℕ) (hk : ∀ q, 1 ≤ k q)
    (s : Finset Nat.Primes) (lt : ∀ q ∈ s, q.val < p.val)
    (full : FullSpecial (H.map (residual p))) (z : SL(2, ZMod (p.val ^ k p))) :
    ∃ y : slice H, (∀ q ∈ s, reduction q (k q) y.val = 1) ∧
      slProjection H p (PadicInt.toZModPow (k p)) y = z := by
  let N := ⨅ q ∈ s, (slProjection H q (PadicInt.toZModPow (k q))).ker
  obtain ⟨n, hn, kill⟩ := simultaneousExponent p hp k hk s lt
  have hn' (x : slice H) : x ^ n ∈ N := by
    refine Subgroup.mem_iInf.mpr fun q => Subgroup.mem_iInf.mpr fun hq => ?_
    rw [MonoidHom.mem_ker, map_pow, kill q hq]
  have hm := moduloPower H p hp _ (hk p) N
    (Adelic.isolatePrime _ (commutatorLift H p hp full) N hn hn')
  obtain ⟨y, hy, hz⟩ := Subgroup.mem_map.mp (hm.symm ▸ (show z ∈ (⊤ : Subgroup _) from
    Subgroup.mem_top z) : z ∈ N.map (slProjection H p (PadicInt.toZModPow (k p))))
  refine ⟨y, ?_, hz⟩
  intro q hq
  have j := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy q) hq)
  change GeneralLinearGroup.map (PadicInt.toZModPow (k q)) (y.val q) = 1
  rw [← projectionGL, j, map_one]

end SerreUniformitySiegelAndNonSplitCartan
