import Mathlib
import EffectivePCFAndArborealGalois.IndexCertificate
import EffectivePCFAndArborealGalois.DensityLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.ArithmeticApplication

export EffectivePCFAndArborealGalois.PreimageAction (action)
export EffectivePCFAndArborealGalois.ArborealInterfaces (EffectiveABC DedekindERH Chebotarev)
export EffectivePCFAndArborealGalois.IndexCertificate (Layer effective_index)
export EffectivePCFAndArborealGalois.CriticalDenominators (PCF)
export EffectivePCFAndArborealGalois.OrbitPrimeRate (TowerSlice event orbitCount)
export EffectivePCFAndArborealGalois.DensityLimit (density rationalFrobenius density_zero explicit_rate)
export EffectivePCFAndArborealGalois.BinaryPortraits (W order)

noncomputable abbrev image (c : ℤ) (n : ℕ) := (action 0 c 0 n).range

def cost (N : ℕ) := 2^N - 1

theorem uniform_index (abc : EffectiveABC) {c : ℤ} (h : ¬PCF 2 c) {N : ℕ}
    (layers : ∀ n ≥ N, Layer c n) (l : ℕ) : (image c l).index ≤ 2^cost N := by
  rcases le_total N l with hl | hl
  · exact effective_index abc h layers l hl
  · calc
      _ ≤ (image c l).index * Nat.card (image c l) := Nat.le_mul_of_pos_right _ Nat.card_pos
      _ = 2^cost l := by rw [Subgroup.index_mul_card, order]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) hl) _)

def dynamics (c x : ℤ) := x^2+c

/-- Inputs at one depth. The group is the computed image in the portrait model. -/
structure FrobeniusData (c z : ℤ) (C : ℝ) (n : ℕ) where
  logDisc : ℝ
  different : logDisc ≤ C*2^n * Nat.card (image c n)
  count : Set (image c n) → ℝ → ℕ
  chebotarev : Chebotarev logDisc count
  badAndEarly : ∀ X : ℝ, 2 ≤ X → (orbitCount (dynamics c) z X : ℝ) ≤
    count (event (image c n)) X + C*2^n

noncomputable def slice {c z : ℤ} {C : ℝ} {n I : ℕ} (h : (image c n).index ≤ I)
    (F : FrobeniusData c z C n) : TowerSlice (dynamics c) z n C I :=
  ⟨image c n,h,F.logDisc,F.different,F.count,F.chebotarev,F.badAndEarly⟩

theorem orbit_primes (abc : EffectiveABC) (erh : DedekindERH)
    (base : Chebotarev 0 rationalFrobenius)
    {c z : ℤ} (h : ¬PCF 2 c) {N : ℕ} (layers : ∀ n ≥ N, Layer c n)
    {C : ℝ} (hC : 1 ≤ C) (F : ∀ n, FrobeniusData c z C n) :
    Filter.Tendsto (density (dynamics c) z) Filter.atTop (nhds 0) ∧
    ∀ X : ℝ, Real.exp 256 ≤ X →
      density (dynamics c) z X ≤ (4*C + 4*((2^cost N : ℕ) : ℝ)*(2+C)) / Real.log (Real.log X) := by
  let T := fun n => slice (uniform_index abc h layers n) (F n)
  exact ⟨density_zero erh base hC T, fun _ hX => explicit_rate erh base hC T hX⟩

end EffectivePCFAndArborealGalois.ArithmeticApplication

#print axioms EffectivePCFAndArborealGalois.ArithmeticApplication.uniform_index
#print axioms EffectivePCFAndArborealGalois.ArithmeticApplication.orbit_primes
