module
public import LehmerHedgehogAndHankelSystems.LhhDworkBinomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries

noncomputable section

variable (p : ℕ)

lemma frobenius_linear {P : PowerSeries ℤ} (h0 : constantCoeff P = 1) :
    coeff 1 (P ^ p) = p * coeff 1 P := by
  have he := jet_power_sub (F := P) (T := 1) h0 (map_one _) p 1
    (by intro i hi; rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi), coeff_zero_eq_constantCoeff,
      h0, map_one])
  simpa [coeff_one] using he

variable [hp : Fact p.Prime]

/-- Coefficientwise divisibility over the ordinary integers. -/
lemma frobenius_difference (P : PowerSeries ℤ) :
    ∃ G : PowerSeries ℤ, P ^ p - expand p hp.out.ne_zero P = p * G := by
  let F := P ^ p - expand p hp.out.ne_zero P
  have h : PowerSeries.map (Int.castRingHom (ZMod p)) F = 0 := by
    dsimp [F]
    rw [map_sub, map_pow, map_expand, sub_eq_zero]
    simpa [ZMod.card] using
      (FiniteField.PowerSeries.expand_card (PowerSeries.map (Int.castRingHom (ZMod p)) P)).symm
  have hd (n : ℕ) : (p : ℤ) ∣ coeff n F := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (coeff n F) = 0
    rw [← coeff_map, h, map_zero]
  choose b hb using hd
  refine ⟨PowerSeries.mk b, ?_⟩
  change F = _
  ext n
  rw [coeff_natCast_mul, coeff_mk, hb]

theorem frobenius_difference_data {P : PowerSeries ℤ} (h0 : constantCoeff P = 1) :
    ∃ G : PowerSeries ℤ, constantCoeff G = 0 ∧ coeff 1 G = coeff 1 P ∧
      P ^ p - expand p hp.out.ne_zero P = p * G := by
  obtain ⟨G,hG⟩ := frobenius_difference p P
  have hp' : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨G, ?_, ?_, hG⟩
  · have he := congrArg constantCoeff hG
    simpa [h0, hp.out.ne_zero, eq_comm] using he
  · have he := congrArg (coeff 1) hG
    rw [map_sub, coeff_expand_of_not_dvd p _ _ hp.out.not_dvd_one, sub_zero,
      frobenius_linear p h0, coeff_natCast_mul] at he
    exact mul_left_cancel₀ hp' he.symm

theorem frobenius_ratio_data {P : PowerSeries ℤ} (h0 : constantCoeff P = 1) :
    ∃ G : PowerSeries ℤ, constantCoeff G = 0 ∧ coeff 1 G = coeff 1 P ∧
      P ^ p = (1 + p * G) * expand p hp.out.ne_zero P := by
  obtain ⟨A,ha,h1,hA⟩ := frobenius_difference_data p h0
  have hu : IsUnit (expand p hp.out.ne_zero P) :=
    isUnit_iff_constantCoeff.mpr (by simp [h0])
  obtain ⟨G,hG⟩ := hu.dvd (a := A)
  have hG0 : constantCoeff G = 0 := by simpa [hG, h0] using ha
  refine ⟨G, hG0, ?_, ?_⟩
  · simpa [hG, coeff_one_mul, h0, hG0] using h1
  rw [sub_eq_iff_eq_add.mp hA, hG]
  ring

/-- Normalize the p-th root of P(X)^p / P(X^p) by the constant term one.
The resulting witnesses include the denominator obstruction. -/
theorem frobenius_root_series {P : PowerSeries ℤ} (h0 : constantCoeff P = 1) :
    ∃ F : PowerSeries ℚ, constantCoeff F = 1 ∧
      F ^ p * expand p hp.out.ne_zero (integralArgument ℚ P) = integralArgument ℚ P ^ p ∧
      exponentialResidues p F 1 (coeff 1 P) := by
  obtain ⟨G,hg,h1,hG⟩ := frobenius_ratio_data p h0
  have he := binomialRoot_residues p hg
  refine ⟨binomialRoot p G, ?_, ?_, h1 ▸ he⟩
  · have hu : constantCoeff ((p : PowerSeries ℚ) * integralArgument ℚ G) = 0 := by
      rw [map_mul, integralArgument_zero hg, mul_zero]
    exact (constantCoeff_subst_of_constantCoeff_zero hu
      (PowerSeries.binomialSeries ℚ (p : ℚ)⁻¹)).trans (by simp)
  rw [binomialRoot_power p hg, integralArgument, integralArgument, ← map_pow, hG,
    map_mul, map_add, map_one, map_mul, map_natCast, map_expand]

/-- For a unit linear coefficient the naive root loses exactly N²/(p-1)
at every N=p^r-1. -/
theorem frobenius_hankel_wall {P : PowerSeries ℤ} (h0 : constantCoeff P = 1)
    (h1 : (↑(coeff 1 P) : ZMod p) ≠ 0) :
    ∃ F : PowerSeries ℚ, constantCoeff F = 1 ∧
      F ^ p * expand p hp.out.ne_zero (integralArgument ℚ P) = integralArgument ℚ P ^ p ∧
      ¬ Budget F ∧
      (∀ N, (hankel N F).det ≠ 0 →
        -(N : ℤ)^2 ≤ ((p : ℤ) - 1) * padicValRat p (hankel N F).det) ∧
      ∀ r N : ℕ, 0 < r → N+1 = p^r → (hankel N F).det ≠ 0 ∧
        ((p : ℤ) - 1) * padicValRat p (hankel N F).det = -(N : ℤ)^2 := by
  obtain ⟨F,hf,he,hr⟩ := frobenius_root_series p h0
  have hu : ((1 : ℤ) : ZMod p) ≠ 0 := by simp
  refine ⟨F,hf,he,residue_no_budget p hr h1,(residue_hankel_optimal p hr hu h1).1,?_⟩
  intro r N h hm
  have hx := residue_hankel_loss p hr hu h1 h hm
  exact ⟨hx.1, hx.2.trans (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right])⟩

/-- Each substituted Artin–Hasse factor has the same factorial-cleared
residues at q as an exponential with the indicated linear coefficient. -/
lemma artinArgument_residues {q : ℕ} [Fact q.Prime] (h : q ≠ p)
    {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    exponentialResidues q (artinArgument p G) 1 (coeff 1 G) := by
  have he := artinProduct_residues q {p} (fun _ => G)
    (by simpa using hp.out) (by simpa using h) (by simp [hg])
  simpa using he

/-- Replacing the naive root by E_p of the integral Frobenius difference
removes p from the denominators, yet forces the full loss at each q
away from p where the linear term is a unit. -/
theorem artinFrobenius_wall {P : PowerSeries ℤ} (h0 : constantCoeff P = 1) :
    ∃ G : PowerSeries ℤ, constantCoeff G = 0 ∧ coeff 1 G = -coeff 1 P ∧
      expand p hp.out.ne_zero P - P ^ p = p * G ∧
      (∃ T : PowerSeries ℤ_[p], PowerSeries.map (algebraMap ℚ ℚ_[p]) (artinArgument p G) =
        toPadicSeries p T) ∧
      ∀ q : ℕ, ∀ [Fact q.Prime], q ≠ p → (↑(coeff 1 P) : ZMod q) ≠ 0 →
        ¬ Budget (artinArgument p G) ∧
        ∀ r N : ℕ, 0 < r → N+1 = q^r → (hankel N (artinArgument p G)).det ≠ 0 ∧
          ((q : ℤ) - 1) * padicValRat q (hankel N (artinArgument p G)).det = -(N : ℤ)^2 := by
  obtain ⟨A,ha,h1,hA⟩ := frobenius_difference_data p h0
  have hg : constantCoeff (-A) = 0 := by rw [map_neg, ha, neg_zero]
  refine ⟨-A,hg, by rw [map_neg, h1], ?_, artinArgument_integral p hg, ?_⟩
  · rw [mul_neg, ← hA, neg_sub]
  intro q hq h hP
  have he := artinArgument_residues p h hg
  have hu : ((1 : ℤ) : ZMod q) ≠ 0 := by simp
  have hv : (↑(coeff 1 (-A)) : ZMod q) ≠ 0 := by
    rw [map_neg, h1, Int.cast_neg]
    exact neg_ne_zero.mpr hP
  refine ⟨residue_no_budget q he hv, ?_⟩
  intro r N hr hm
  have hx := residue_hankel_loss q he hu hv hr hm
  exact ⟨hx.1, hx.2.trans (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right])⟩

#print axioms frobenius_linear
#print axioms frobenius_difference
#print axioms frobenius_difference_data
#print axioms frobenius_ratio_data
#print axioms frobenius_root_series
#print axioms frobenius_hankel_wall
#print axioms artinArgument_residues
#print axioms artinFrobenius_wall

end
end LehmerHedgehogAndHankelSystems

