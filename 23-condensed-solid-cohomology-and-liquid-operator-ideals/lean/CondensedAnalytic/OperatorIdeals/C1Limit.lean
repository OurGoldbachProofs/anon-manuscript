import CondensedAnalytic.OperatorIdeals.C1Finite
import CondensedAnalytic.OperatorIdeals.C1Select
import CondensedAnalytic.LiquidTheory.StripProduct

/-! Finite heads and two residual products. The limit is taken only
after bounding an infimum over actual countable expansions. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.LiquidTheory.Spectrum Finset Filter
open scoped Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}
  {φ : ℕ → E →L[ℝ] ℝ} {s : ℕ → F} {ψ : ℕ → F →L[ℝ] ℝ} {t : ℕ → G}

def prices (T : E →L[ℝ] F) (p : ℝ) : Set ℝ :=
  {q | ∃ (f : ℕ → E →L[ℝ] ℝ) (y : ℕ → F), HasSum (atoms f y) T ∧
    Moment (size f y) p ∧ magnitude p (size f y) = q}
def nu (T : E →L[ℝ] F) (p : ℝ) := sInf (prices T p)

lemma prices_nn (T : E →L[ℝ] F) (p : ℝ) : ∀ z ∈ prices T p, 0 ≤ z := by
  rintro z ⟨f,y,_,_,rfl⟩
  exact magnitude_nn _ (size_nn f y)

lemma Fits.price {L : ℝ} (hf : Fits A L) : nu A (1/3) ≤ L^3 := by
  obtain ⟨f,y,hs,hm,hb⟩ := hf
  refine (csInf_le (s := prices A (1/3)) ⟨0,prices_nn _ _⟩ ⟨f,y,hs,hm,rfl⟩).trans ?_
  rw [magnitude,show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ (tsum_nonneg fun i => Real.rpow_nonneg (size_nn ..) _) hb _

lemma coarse [CompleteSpace F] [CompleteSpace G] (hf : HasSum (atoms φ s) A)
    (hg : HasSum (atoms ψ t) D) (hs : Moment (size φ s) (1/2)) (ht : Moment (size ψ t) (1/2)) :
    Fits (D.comp A) (K * capacity (size φ s) * capacity (size ψ t)) := by
  obtain ⟨f,y,h₁,h₂,h₃⟩ := CondensedAnalytic.LiquidTheory.Price.improved hf hg hs ht
  refine ⟨f,y,h₁,h₂,?_⟩
  have hn : 0 ≤ K := root_nn (by norm_num)
  apply (pow_le_pow_iff_left₀ (tsum_nonneg fun i => Real.rpow_nonneg (size_nn ..) _)
    (mul_nonneg (mul_nonneg hn (potential_nn _)) (potential_nn _)) (by decide : 3 ≠ 0)).mp
  change _ ≤ (K * capacity (size φ s) * capacity (size ψ t))^3
  rw [mul_pow,mul_pow,capacity_cube,capacity_cube,show K^3 = 27/16 from root_cube (by norm_num)]
  rwa [magnitude,show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h₃

def keep {W : Type} [Zero W] (I : Finset ℕ) (t : ℕ → W) (i : ℕ) :=
  if i ∈ I then t i else 0

lemma keep_sum (ψ : ℕ → F →L[ℝ] ℝ) (t : ℕ → G) (I : Finset ℕ) :
    HasSum (atoms ψ (keep I t)) (CondensedAnalytic.LiquidTheory.Approx.partialSum ψ t I) := by
  have he : CondensedAnalytic.LiquidTheory.Approx.partialSum ψ t I = ∑ i ∈ I, atoms ψ (keep I t) i :=
    sum_congr rfl fun i hi => by simp [atoms,keep,hi]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [atoms,keep,hi]

lemma keep_mass {W : Type} [NormedAddCommGroup W] (ψ : ℕ → F →L[ℝ] ℝ) (t : ℕ → W) (I : Finset ℕ) :
    Moment (size ψ (keep I t)) (1/2) ∧ capacity (size ψ (keep I t)) = credit (size ψ t) I := by
  have he : HasSum (fun i => Real.sqrt (size ψ (keep I t) i)) (CondensedAnalytic.LiquidTheory.Price.total (size ψ t) I) := by
    have hh : CondensedAnalytic.LiquidTheory.Price.total (size ψ t) I = ∑ i ∈ I, Real.sqrt (size ψ (keep I t) i) :=
      sum_congr rfl fun i hi => by simp [size,keep,hi]
    rw [hh]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [size,keep,hi]
  exact ⟨by simpa only [Real.sqrt_eq_rpow,Moment] using he.summable,congrArg potential he.tsum_eq⟩

lemma tail_sum {W : Type} [NormedAddCommGroup W] {s : ℕ → W} (hs : Moment (size φ s) (1/2)) (I : Finset ℕ) :
    HasSum (fun i => Real.sqrt (size φ (eraseOn I s) i))
      ((∑' i, Real.sqrt (size φ s i)) - CondensedAnalytic.LiquidTheory.Price.total (size φ s) I) := by
  have ha : Summable (fun i => Real.sqrt (size φ s i)) := by
    simpa only [Real.sqrt_eq_rpow,Moment] using hs
  have he : HasSum (fun i => Real.sqrt (size φ (keep I s) i)) (CondensedAnalytic.LiquidTheory.Price.total (size φ s) I) := by
    have hh : CondensedAnalytic.LiquidTheory.Price.total (size φ s) I = ∑ i ∈ I, Real.sqrt (size φ (keep I s) i) :=
      sum_congr rfl fun i hi => by simp [size,keep,hi]
    rw [hh]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [size,keep,hi]
  refine (ha.hasSum.sub he).congr_fun fun i => ?_
  by_cases hi : i ∈ I <;> simp [size,eraseOn,keep,hi]

lemma tail_moment {W : Type} [NormedAddCommGroup W] {s : ℕ → W} (hs : Moment (size φ s) (1/2)) (I : Finset ℕ) :
    Moment (size φ (eraseOn I s)) (1/2) := by
  simpa only [Real.sqrt_eq_rpow,Moment] using (tail_sum hs I).summable

lemma tail_limit {W : Type} [NormedAddCommGroup W] {s : ℕ → W} (hs : Moment (size φ s) (1/2)) :
    Tendsto (fun I => capacity (size φ (eraseOn I s))) atTop (𝓝 0) := by
  have ha : Summable (fun i => Real.sqrt (size φ s i)) := by
    simpa only [Real.sqrt_eq_rpow,Moment] using hs
  have hh := tendsto_const_nhds (x := ∑' i, Real.sqrt (size φ s i)) |>.sub ha.hasSum
  rw [sub_self] at hh
  have hc : Continuous potential := root_cont.pow 2
  have hx := (hc.tendsto _).comp hh
  rw [potential_zero] at hx
  exact hx.congr' (Eventually.of_forall fun I => congrArg potential (tail_sum hs I).tsum_eq.symm)

variable [CompleteSpace F] [CompleteSpace G]

lemma compose_le (hf : HasSum (atoms φ s) A) (hg : HasSum (atoms ψ t) D)
    (hs : Moment (size φ s) (1/2)) (ht : Moment (size ψ t) (1/2)) :
    nu (D.comp A) (1/3) ≤ improved^3 * magnitude (1/2) (size φ s) * magnitude (1/2) (size ψ t) := by
  let P := capacity (size φ s)
  let Q := capacity (size ψ t)
  let X I := capacity (size φ (eraseOn I s))
  let Y I := capacity (size ψ (eraseOn I t))
  have h₁ : Tendsto X atTop (𝓝 0) := tail_limit hs
  have h₂ : Tendsto Y atTop (𝓝 0) := tail_limit ht
  have hl := ((tendsto_const_nhds (x := improved * P * Q) |>.add
    (h₂.const_mul (K*P))).add ((h₁.const_mul K).mul_const Q)).pow 3
  rw [mul_zero,mul_zero,zero_mul,add_zero,add_zero,mul_pow,mul_pow] at hl
  rw [← capacity_cube,← capacity_cube]
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun I => ?_
  let D₀ := CondensedAnalytic.LiquidTheory.Approx.partialSum ψ t I
  let A₀ := CondensedAnalytic.LiquidTheory.Approx.partialSum φ s I
  have hp : 0 ≤ P := potential_nn _
  have h₃ : Fits (D₀.comp A₀) (improved * P * Q) :=
    (finiteProduct selection φ s ψ t I I).mono (mul_le_mul
      (mul_le_mul_of_nonneg_left (credit_le hs I) improved_gt.le)
      (credit_le ht I) (credit_nn _ _) (mul_nonneg improved_gt.le hp))
  have h₄ := coarse hf (erase_sum hg I) hs (tail_moment ht I)
  have h₅ := coarse (erase_sum hf I) (keep_sum ψ t I) (tail_moment hs I) (keep_mass ψ t I).1
  rw [(keep_mass ψ t I).2] at h₅
  have hk : 0 ≤ K := root_nn (by norm_num)
  have h₆ := (h₃.add h₄).add (h₅.mono (mul_le_mul_of_nonneg_left (credit_le ht I)
    (mul_nonneg hk (potential_nn _))))
  have he : D₀.comp A₀ + (D-D₀).comp A + D₀.comp (A-A₀) = D.comp A := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
    abel
  rw [← he]
  exact h₆.price

end CondensedAnalytic.OperatorIdeals.C1
