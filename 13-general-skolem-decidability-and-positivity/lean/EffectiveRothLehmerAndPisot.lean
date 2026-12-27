module

public import EffectiveRothLehmerAndPisot.AbelianWitness
public import EffectiveRothLehmerAndPisot.DegenerateQuotient
public import EffectiveRothLehmerAndPisot.DobrowolskiMahler
public import EffectiveRothLehmerAndPisot.ExceptionalFractions
public import EffectiveRothLehmerAndPisot.HurwitzLimit
public import EffectiveRothLehmerAndPisot.PolynomialContact
public import EffectiveRothLehmerAndPisot.QuotientCeiling
public import EffectiveRothLehmerAndPisot.RealConjugates
public import EffectiveRothLehmerAndPisot.SharpMeasures
public import EffectiveRothLehmerAndPisot.SmythPlastic
public import EffectiveRothLehmerAndPisot.StrassmannResidues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real

theorem index_from_measure {x : ℂ} (hi : IsIntegral ℤ x) (hx : x ≠ 0)
    (h : measureOf x ≠ 1) (hd : 3 ≤ (minpoly ℚ x).natDegree)
    {H : ℝ} {n : ℕ}
    (hr : (n : ℝ) * log (measureOf x) ≤ H * (minpoly ℚ x).natDegree) :
    let d : ℝ := (minpoly ℚ x).natDegree
    (n : ℝ) * (log (log d) / log d)^3 ≤ (2048 * 257^3) * H * d := by
  have t := dobrowolski hi (fun i hpos he => h ((kronecker_iff hi hx).mpr ⟨i,hpos,he⟩)) hd
  change 1 / (2048 * (257:ℝ)^3) *
    (log (log (minpoly ℚ x).natDegree) / log (minpoly ℚ x).natDegree)^3 ≤ log (measureOf x) at t
  dsimp only
  linarith only [hr, mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) n)]

theorem scan_from_height {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (M : Matrix ι ι ℤ) (hM : Nat.Coprime M.det.natAbs p)
    (L : Matrix ι ι ℤ →+ ℤ) :
    ∃ e : ℕ, 0 < e ∧ e ≤ Nat.card (Matrix ι ι (ZMod (p^2)))ˣ ∧
      ∀ b m B : ℕ, L (M^(b+e*m)) ≠ 0 →
      ∀ δ A C : ℝ, 0 < δ → 0 ≤ A → 0 ≤ C → ((4*A+C)/δ)^2 ≤ B →
      (∀ n : ℕ, 0 < n → L (M^(b+e*n)) = 0 → (n:ℝ)*δ ≤ A*log (n+2) + C) →
      (∀ n, n ∈ strassmannScan (fun j ↦ L (M^(b+e*j)) = 0) B ↔ L (M^(b+e*n)) = 0) ∧
      (strassmannScan (fun j ↦ L (M^(b+e*j)) = 0) B).card ≤
        min (padicValInt p (L (M^(b+e*m)))) (B+1) := by
  obtain ⟨e, he, hN, hs⟩ := strassmann_residue_scan M hM L
  refine ⟨e, he, hN, ?_⟩
  intro b m B hm δ A C hd ha hc hb hh
  apply hs b m B hm
  intro n hn
  rcases Nat.eq_zero_or_pos n with hz | hp
  · exact hz ▸ Nat.zero_le _
  · have hh' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hp)
    exact Nat.cast_le (α := ℝ) |>.mp ((index_square hh' hd ha hc (hh n hp hn)).trans hb)

#print axioms index_from_measure
#print axioms scan_from_height

end EffectiveRothLehmerAndPisot
