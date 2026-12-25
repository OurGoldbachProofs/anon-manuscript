import AffineShiftedStrip.OperatorA

/-! An elementary obstruction to the literal center. Only compactness in
the fixed residue space is needed. We do not estimate any individual
nonprincipal character sum. -/
namespace AffineShiftedStrip.PrimeLayers
open Finset Filter Topology Polynomial Places AffineShiftedStrip.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem deficient_gram {ι : Type*} [Fintype ι] (v : ℕ → ι → ℝ) (s : ι → ℝ)
    (hs : 0 < ∑ i, s i) (square : ∀ i, s i * s i = s i)
    (bound : ∀ n i, v n i ∈ Set.Icc (0:ℝ) 1)
    (supp : ∀ n i, v n i * s i = v n i)
    (gap : ∀ n, ∑ i, v n i < 1) (lim : Tendsto (fun n => ∑ i, v n i) atTop (𝓝 1)) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᶠ n in atTop, ε ≤ |(∑ i, v m i * v (ψ n) i) - 1/(∑ i, s i)| := by
  let r := ∑ i, s i
  have compact := isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨p,_,ψ,hψ,hp⟩ := compact.tendsto_subseq (x := v)
    (fun n => Set.mem_univ_pi.mpr (bound n))
  have hc (i : ι) : Tendsto (fun n => v (ψ n) i) atTop (𝓝 (p i)) :=
    tendsto_pi_nhds.mp hp i
  have ps : ∑ i, p i*s i = 1 := by
    have ht := tendsto_finsetSum univ (fun i _ => (hc i).mul_const (s i))
    simp only [supp] at ht
    exact tendsto_nhds_unique ht (lim.comp hψ.tendsto_atTop)
  have exists_row : ∃ m, ∑ i, v m i * p i ≠ 1/r := by
    by_contra! all
    have pp : ∑ i, p i*p i = 1/r := by
      have ht := tendsto_finsetSum univ (fun i _ => (hc i).mul_const (p i))
      simp only [all] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hr : 0 < r := hs
    have sqs : ∑ i, (p i-s i/r)^2 = 0 := by
      have e (i : ι) : (p i-s i/r)^2 = p i*p i - 2*(p i*s i)/r + s i/r^2 := by
        conv_rhs => rhs; lhs; rw [← square i]
        ring
      simp only [e,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,pp,ps]
      change 1/r - 2*1/r + r/r^2 = 0
      field_simp
      ring
    have unif (i : ι) : p i = s i/r := by
      have t := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (p i-s i/r))).mp sqs i (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp t)
    have e := all 0
    simp only [unif,← mul_div_assoc,supp,← sum_div] at e
    exact (gap 0).ne ((div_left_inj₀ hr.ne').mp e)
  obtain ⟨m,hm⟩ := exists_row
  let δ := |(∑ i, v m i * p i) - 1/r|
  have hd : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hm)
  refine ⟨m,δ/2,half_pos hd,ψ,hψ,?_⟩
  have het := ((tendsto_finsetSum univ
    (fun i _ => (hc i).const_mul (v m i))).sub_const (1/r)).abs
  exact (het.eventually_const_lt (half_lt_self hd)).mono (fun _ h => h.le)

variable {K : Type*} [Field K] [Fintype K] {h : K[X]}

def normalized (h : K[X]) (n : ℕ) (i : AdjoinRoot h) :=
  vectors h n i / (Fintype.card K:ℝ)^n

theorem relative_mass (hh : h.Monic) :
    Tendsto (fun n : ℕ => mass h n / (Fintype.card K:ℝ)^n) atTop (𝓝 1) := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  have hq' : 0 < q := by linarith
  have ht := (tendsto_const_nhds (x := (h.natDegree:ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hq)
  have hl := ht.const_sub 1
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hm := div_le_div_of_nonneg_right (mass_lower hh.ne_zero hn) (pow_pos hq' n).le
    rw [sub_div,show (Fintype.card K:ℝ)^n / q^n = 1 from div_self (by positivity)] at hm
    exact hm
  exact Eventually.of_forall fun n => (div_le_one (by positivity)).mpr (mass_le h n)

theorem deficient_progression (hh : h.Monic) (hu : ¬ IsUnit h) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, 0 < f n ∧ mass h (f n) < (Fintype.card K:ℝ)^(f n) := by
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hh.ne_zero
  let P : Place K := ⟨normalize p,monic_normalize hp.ne_zero,(normalize_associated p).symm.irreducible hp⟩
  have hk : 0 < deg P := deg_pos P
  refine ⟨fun n => deg P*(n+1),fun i j e => Nat.mul_lt_mul_of_pos_left (by omega) hk,fun n => ?_⟩
  dsimp only
  have hm : 0 < deg P*(n+1) := Nat.mul_pos hk (by omega)
  have hi : P ∈ removed h (deg P*(n+1)) :=
    mem_filter.mpr ⟨(mem_bases hm P).mpr (dvd_mul_right _ _),(normalize_associated p).dvd.trans hd⟩
  rw [mass_exact h hm]
  exact ⟨hm,sub_lt_self _ (sum_pos' (fun _ _ => by positivity) ⟨P,hi,by exact_mod_cast hk⟩)⟩

theorem discrepant_row (hh : h.Monic) (hu : ¬ IsUnit h) [Fintype (AdjoinRoot h)] :
    ∃ m : ℕ, 0 < m ∧ mass h m < (Fintype.card K:ℝ)^m ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᶠ n in atTop, ε ≤ |(∑ i, normalized h m i * normalized h (φ n) i) - 1/totient h| := by
  obtain ⟨f,hf,loss⟩ := deficient_progression hh hu
  have norm (n : ℕ) : ∑ i, normalized h (f n) i = mass h (f n)/(Fintype.card K:ℝ)^(f n) := by
    rw [← vector_mass h, L, sum_div]
    rfl
  have nn (n : ℕ) (i : AdjoinRoot h) : 0 ≤ normalized h (f n) i := by
    unfold normalized vectors v
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by unfold starUnit; split <;> norm_num)
    apply sum_nonneg
    intro A _
    split
    · change 0 ≤ mangoldt A.val
      unfold mangoldt
      split <;> positivity
    exact le_rfl
  have less (n : ℕ) : ∑ i, normalized h (f n) i < 1 := by
    rw [norm]
    exact (div_lt_one (by positivity)).mpr (loss n).2
  have sup (n : ℕ) (i : AdjoinRoot h) : normalized h (f n) i * starUnit i = normalized h (f n) i := by
    rw [normalized, div_mul_eq_mul_div,(supported h (f n)) i]
  have limit : Tendsto (fun n => ∑ i, normalized h (f n) i) atTop (𝓝 1) := by
    simp only [norm]
    exact (relative_mass hh).comp hf.tendsto_atTop
  obtain ⟨j,ε,hε,ψ,hψ,hp⟩ := deficient_gram (fun n => normalized h (f n)) starUnit phi_pos
    (fun i => by unfold starUnit; split <;> norm_num)
    (fun n i => ⟨nn n i,(single_le_sum (fun k _ => nn n k) (mem_univ i)).trans (less n).le⟩)
    sup less limit
  rw [← quotient_totient hh]
  exact ⟨f j,(loss j).1,(loss j).2,ε,hε,f ∘ ψ,hf.comp hψ,hp⟩

end
end AffineShiftedStrip.PrimeLayers
