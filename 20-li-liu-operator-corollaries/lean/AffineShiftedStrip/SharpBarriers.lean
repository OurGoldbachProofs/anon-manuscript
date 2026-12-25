import AffineShiftedStrip.DisproofsAndBarriers
namespace AffineShiftedStrip
open Finset Asymptotics Filter
noncomputable section

theorem envelopeTests (a ρ : ℝ) :
    (1-2*a*(1+1) < 0 ↔ 1/4 < a) ∧ (1-2*(1/8)*(1+ρ) < 0 ↔ 3 < ρ) := by
  constructor <;> constructor <;> intro h <;> linarith

section Spike
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def spike (i : ι) (t : ℝ) (j : ι) := t * ((if j = i then 1 else 0) - 1 / Fintype.card ι)

theorem spikeZero (i : ι) (t : ℝ) : ∑ j, spike i t j = 0 := by
  let : Nonempty ι := ⟨i⟩
  have p : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  rw [show spike i t = fun j => t * ((if j = i then 1 else 0) - 1/Fintype.card ι) by rfl,
      ← mul_sum, sum_sub_distrib]
  simp [p]

theorem spikePair (i : ι) (t : ℝ) (v : ι → ℝ) :
    ∑ j, spike i t j*v j = t*(v i - (∑ j, v j) / Fintype.card ι) := by
  simp only [spike,mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul]
  simp [div_eq_mul_inv,mul_comm]

theorem spikeEnergy (i : ι) (c d : ℝ) :
    ∑ j, spike i (c*d) j ^ 2 ≤ c^2*d^2 := by
  rw [← mul_pow]
  simp only [sq,spikePair,spikeZero,zero_div,sub_zero]
  simp only [spike,ite_true]
  linarith only [mul_nonneg (sq_nonneg (c*d))
    (show 0 ≤ 1/(Fintype.card ι:ℝ) by positivity)]

theorem shortPair (i : ι) (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (v : ι → ℝ) (hi : v i = 1)
    (hm : (∑ j, v j)/Fintype.card ι ∈ Set.Icc (0:ℝ) (1/2)) :
    ∑ j, spike i (c*d) j*v j ∈ Set.Icc (c*d/2) (c*d) := by
  rw [spikePair,hi]
  have p := mul_nonneg hc hd
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hm.2 p],
    by linarith only [mul_le_mul_of_nonneg_left hm.1 p]⟩
end Spike

theorem pathCeiling (R l w : ℕ → ℝ)
    (h : (fun n => R n * l n) =o[atTop] (fun n : ℕ => (n:ℝ)))
    (k : (fun n => l n / R n) =O[atTop] (fun n : ℕ => Real.log n))
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hw : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n ≤ l n) :
    (fun n => w n ^ 2) =o[atTop] (fun n : ℕ => n * Real.log n) := by
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (h.mul_isBigO k)
  apply IsBigO.of_bound 1
  filter_upwards [hR,hw] with n hr hn
  rw [one_mul,show R n*l n * (l n / R n) = l n ^ 2 by field_simp]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hn.1 hn.2 _

/-- Averaging in the exchanged modulus. The main term per surviving
modulus is at least one. The remainder is charged over the whole family. -/
theorem massFloor {ι : Type*} [Fintype ι] (w main err : ι → ℝ) (hit : ι → Prop)
    [DecidablePred hit] (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, hit i → 1 ≤ main i) (h : ∀ i, hit i → main i - |err i| ≤ w i) :
    ((univ.filter hit).card:ℝ) - (∑ i, |err i|) ≤ ∑ i, w i := by
  rw [show ((univ.filter hit).card:ℝ) = ∑ i, if hit i then (1:ℝ) else 0 by
        rw [← sum_filter]; simp, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  split
  next hi => linarith [h i hi,hm i hi]
  linarith [hw i,abs_nonneg (err i)]

theorem roughFloor (W total main err : ℝ) (hW : 0 < W)
    (hsize : 1/W ≤ main) (hAP : main - err ≤ total) (he : err ≤ 1/(2*W)) :
    1/(2*W) ≤ total := by
  have h : 1/W = 2*(1/(2*W)) := by field_simp
  linarith

theorem twoPrimeFloor (V L U diag main total err : ℝ) (hu : 0 < U) (hl : 0 ≤ L)
    (hv : L ≤ V) (hdiag : diag ≤ L^2 / 2)
    (hpairs : (V^2 - diag) / U ≤ 2 * main)
    (hAP : main-err ≤ total) (he : err ≤ L^2/(8*U)) :
    L^2/(8*U) ≤ total := by
  have hd := div_le_div_of_nonneg_right (show L^2/2 ≤ V^2-diag by linarith only [hdiag,pow_le_pow_left₀ hl hv 2]) hu.le
  have hs : L^2/2/U = 4*(L^2/(8*U)) := by ring
  linarith only [hd,hs,hpairs,hAP,he]

theorem exchangedSign {M : Type*} [Monoid M] [IsRightCancelMul M]
    (a b z : M) (hab : a ≠ b) :
    ∃ ξ : M → ℝ, (∀ m, |ξ m| = 1) ∧ ξ (a*z) = 1 ∧ ξ (b*z) = -1 ∧
      ¬∃ γ : M → ℝ, ∀ p, ξ (p*z) = γ z := by
  classical
  let ξ := fun m => if m = a*z then (1:ℝ) else -1
  have ha : ξ (a*z) = 1 := by simp [ξ]
  have hb : ξ (b*z) = -1 := by simp [ξ,hab.symm]
  refine ⟨ξ, fun m => by unfold ξ; split <;> norm_num, ha,hb,?_⟩
  rintro ⟨γ,hγ⟩
  linarith [hγ a,hγ b]

end
end AffineShiftedStrip
