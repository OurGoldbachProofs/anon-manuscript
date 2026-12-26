import CondensedCrown.CrownPrice
import CondensedCrown.CrownBudget

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

open Budget
variable {q l k : ℕ} {ι : Type} [Fintype ι]

/-- The threshold depends only on fixed dimensions and the tensor constant. -/
structure Large (q : ℕ) : Prop where
  field : 5 ≤ q
  dims : n + 1 ≤ q
  coef : 3^((n:ℕ)+1) + 1 ≤ (q:ℝ)
  factor : 4*((b:ℝ)^2+3) ≤ (q:ℝ)
  residual : (((n*(b-d)+n+1:ℕ):ℝ)+2) ≤ (q:ℝ)

lemma Large.big (h : Large q) : 4 ≤ (q:ℝ) := by
  exact_mod_cast ((by decide : 4 ≤ 5).trans h.field)

lemma Large.one (h : Large q) : 1 ≤ (q:ℝ) := by linarith only [h.big]

lemma Large.primeSize (h : Large q) : 3 ≤ q := (by decide : 3 ≤ 5).trans h.field

lemma f_mono {j m : ℕ} (l : ℕ) (h : j ≤ m) : f l j ≤ f l m := by
  unfold f
  have hm : (j:ℝ) ≤ m := by exact_mod_cast h
  gcongr

open CondensedZenith.Direct in
lemma rate_bound {j : ℕ} (h : Large q) (hl : l ≤ j) (hj : j ≤ b) {m : ℝ} (hm : 0 ≤ m) :
    rate ((q:ℝ)^sampling j l) ((q:ℝ)^(l*j)) ((q:ℝ)^(l*l)) m (((l:ℝ)*j)*q+2) ≤
      m * (q:ℝ)^(f l j+3) := by
  have hp : 0 < (q:ℝ) := lt_of_lt_of_le zero_lt_one h.one
  have hf : 4*((j:ℝ)^2+3) ≤ (q:ℝ) := by
    refine le_trans ?_ h.factor
    gcongr
  have hs : ((l*(j-l):ℕ):ℝ) ≤ 3*sampling j l + 2 := by
    exact_mod_cast (show l*(j-l) ≤ 3*sampling j l+2 by unfold sampling; omega)
  rw [Nat.cast_mul,Nat.cast_sub hl] at hs
  refine (exact_rate h.one hl hm).trans ?_
  calc
    _ = m * (((q:ℝ)^(l*j)/q^sampling j l) * (4*((j:ℝ)^2+3)) * q) := by ring
    _ ≤ m * (((q:ℝ)^(l*j)/q^sampling j l) * q * q) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hm
      rw [← Real.rpow_natCast (q:ℝ) (l*j),← Real.rpow_natCast (q:ℝ) (sampling j l),
        ← Real.rpow_sub hp,mul_assoc,← pow_two,← Real.rpow_natCast (q:ℝ) 2,
        ← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le h.one
      unfold f
      push_cast
      linarith only [hs]

variable [Fact q.Prime] {U X Y : Type}
  [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
  [AddCommGroup X] [Module (ZMod q) X] [Fintype X]
  [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]

lemma impossible {j : ℕ} (hl : finrank (ZMod q) U = l)
    (hj : finrank (ZMod q) Y = j) (h : j < l) (A : U →ₗ[ZMod q] Y) :
    full A = 0 := by
  have hn : ¬Function.Injective A := fun ha =>
    h.not_ge (by simpa only [hl,hj] using LinearMap.finrank_le_finrank_of_injective ha)
  simp [full,hn]

open CondensedZenith.Direct in
theorem basic {j : ℕ} (h : Large q) (hl : finrank (ZMod q) U = l)
    (hy : finrank (ZMod q) Y = j) (hj : j ≤ b) (A : ι → U →ₗ[ZMod q] Y) :
    Priced q (fun i z => full (A i - A z)) (f l j + 3) := by
  by_cases hh : l ≤ j
  · have hp := pow_pos ((show 0 < 5 by decide).trans_le h.field) (sampling j l)
    have he := rectangular h.primeSize hl hy hp A
    rw [Nat.cast_pow] at he
    exact he.mono (rate_bound h hh hj (Nat.cast_nonneg _))
  simp_rw [impossible hl hy (lt_of_not_ge hh)]
  exact Priced.zero _ _

end CondensedCrown.Crown
