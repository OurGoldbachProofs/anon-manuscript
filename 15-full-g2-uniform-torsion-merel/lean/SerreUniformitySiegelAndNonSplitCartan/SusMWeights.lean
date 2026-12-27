import SerreUniformitySiegelAndNonSplitCartan.SusAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped MatrixGroups commutatorElement

noncomputable def residualCost (S : Finset Nat.Primes) : ℕ :=
  ∏ q ∈ S, Nat.card SL(2, ZMod q.val)

noncomputable def loss (S : Finset Nat.Primes) (p : Nat.Primes) : ℕ :=
  (4 * residualCost S).factorization p.val

noncomputable def rootDepth (S : Finset Nat.Primes) (e : Nat.Primes → ℕ) (p : Nat.Primes) :=
  2 * e p + loss S p

theorem costPos (S : Finset Nat.Primes) : 0 < residualCost S :=
  Finset.prod_pos fun _ _ => Nat.card_pos

theorem removeUnit {m : ℕ} (p : Nat.Primes) (hm : 0 < m) :
    ∃ u : PadicInt p.val, IsUnit u ∧
      (m : PadicInt p.val) = (p.val : PadicInt p.val) ^ m.factorization p.val * u := by
  refine ⟨↑(m / p.val ^ m.factorization p.val), ?_, ?_⟩
  · rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl p.property hm.ne')
  · exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self m p.val).symm

theorem clearUnits (S : Finset Nat.Primes) (p : Nat.Primes) (e : Nat.Primes → ℕ)
    (he : 0 < e p) (b : ℕ) (hb : p.val.Coprime b) (z : PadicInt p.val) :
    let r := (p.val : PadicInt p.val) ^ e p
    ∃ t : PadicInt p.val, ↑(residualCost S * b) * (4 * r ^ 2 * (1+r) * t) =
      (p.val : PadicInt p.val) ^ rootDepth S e p * z := by
  intro r
  obtain ⟨u,hu,eu⟩ := removeUnit p (Nat.mul_pos (by decide : 0 < 4) (costPos S))
  have hv : IsUnit (b : PadicInt p.val) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hb)
  have hw : IsUnit (1+r) := by simpa [r] using onePlusLevelUnit he (1 : PadicInt p.val)
  obtain ⟨v,hv'⟩ := ((hu.mul hv).mul hw).exists_right_inv
  refine ⟨v*z, ?_⟩
  rw [Nat.cast_mul, rootDepth, pow_add, Nat.mul_comm 2, pow_mul]
  have ev : (4 : PadicInt p.val) * ↑(residualCost S) =
      (p.val : PadicInt p.val) ^ loss S p * u := by simpa [loss] using eu
  change _ = r ^ 2 * _ * z
  calc
    _ = (4 * ↑(residualCost S)) * r ^ 2 * ↑b * (1+r) * v * z := by ring
    _ = r ^ 2 * ((p.val : PadicInt p.val) ^ loss S p) * (u * ↑b * (1+r) * v) * z := by
      rw [ev]; ring
    _ = _ := by rw [hv',mul_one]

def otherPowers (S : Finset Nat.Primes) (p : Nat.Primes) (k : Nat.Primes → ℕ) :=
  ∏ q ∈ S.erase p, q.val ^ (k q - 1)

theorem otherCoprime (S : Finset Nat.Primes) (p : Nat.Primes) (k : Nat.Primes → ℕ) :
    p.val.Coprime (otherPowers S p k) := by
  refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right _ ?_
  exact (Nat.coprime_primes p.property q.property).mpr
    fun eq => (Finset.mem_erase.mp hq).1 (Subtype.ext eq.symm)

theorem annihilateOther {H : Subgroup IntegralGroup} {S : Finset Nat.Primes}
    {p q : Nat.Primes} {k : Nat.Primes → ℕ} (hq : q ∈ S) (hne : q ≠ p) (hk : 1 ≤ k q)
    (g : slice H) :
    reduction q (k q) (g.val ^ (residualCost S * otherPowers S p k)) = 1 := by
  let x := slProjection H q (PadicInt.toZModPow (k q)) g
  have dvd : Nat.card SL(2, ZMod q.val) * q.val ^ (k q - 1) ∣
      residualCost S * otherPowers S p k :=
    mul_dvd_mul (Finset.dvd_prod_of_mem (fun q : Nat.Primes => Nat.card SL(2, ZMod q.val)) hq)
      (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val ^ (k q - 1)) (Finset.mem_erase.mpr ⟨hne,hq⟩))
  obtain ⟨a,ha⟩ := dvd
  have h := Adelic.primePowerExponent hk x
  have zero : x ^ (residualCost S * otherPowers S p k) = 1 := by rw [ha,pow_mul,h,one_pow]
  rw [map_pow]
  change (GeneralLinearGroup.map (PadicInt.toZModPow (k q)) (g.val q)) ^ _ = 1
  rw [← projectionGL, ← map_pow, zero, map_one]

end SerreUniformitySiegelAndNonSplitCartan
