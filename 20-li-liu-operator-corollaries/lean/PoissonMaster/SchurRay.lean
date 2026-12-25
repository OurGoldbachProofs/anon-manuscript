import PoissonMaster.ContinuousWall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def flatFactor (c ε x : ℝ) := if ε < x then c/x else 0

def flat (c ε : ℝ) : Family := fun _ z =>
  ⟨total z, ∏ i, flatFactor c ε (z i), fun _ => 0⟩

theorem flat_insert (c ε : ℝ) {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Coord n) :
    flat c ε (n+1) (insert i x z) =
      ⟨total z+x,flatFactor c ε x * (flat c ε n z).c, fun _ => 0⟩ := by
  unfold flat
  rw [total_insert,Fin.prod_univ_succAbove _ i]
  simp only [insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem flat_symmetric (c ε : ℝ) : Symmetric (flat c ε) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro n i x z
  rw [flat_insert,flat_insert]

theorem flat_regular (c ε : ℝ) {n : ℕ} (z : Coord n) (hz : z ∈ simplex n) :
    Regular (flat c ε n z) := by
  refine ⟨⟨Finset.sum_nonneg (s := Finset.univ) fun i _ => (hz.1 i).le,hz.2⟩,intervalIntegrable_const,
    intervalIntegrable_const,?_⟩
  simp [flat]

theorem const_mass (s a : ℝ) : mass ⟨s,a,fun _ => 0⟩ = (1-s)*a^2 := by
  simp [mass,energy,Layer.r]

theorem flat_mass (c ε : ℝ) {n : ℕ} (z : Coord n) :
    mass (flat c ε n z) = (1-total z)*(flat c ε n z).c^2 := const_mass _ _

theorem simplex_small {n : ℕ} (z : Coord n) (hz : z ∈ simplex n) :
    z ∈ Icc (0:Coord n) 1 := by
  refine ⟨fun i => (hz.1 i).le,fun i => ?_⟩
  exact (Finset.single_le_sum (f := z) (fun j _ => (hz.1 j).le) (Finset.mem_univ i)).trans hz.2.le

theorem cutoff_integrable {c ε : ℝ} (hε : 0 < ε) (n : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun z : Coord n => density z * ((flat c ε n z).c^2 * φ (total z))) := by
  let S := {z : Coord n | (∀ i, ε < z i) ∧ total z < 1}
  have hm : MeasurableSet S := by
    unfold S
    rw [ofPred_and,ofPred_forall]
    refine (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurableSet_lt ?_ measurable_const)
    unfold total; fun_prop
  have hs (z : Coord n) (hz : z ∈ S) : z ∈ simplex n := ⟨fun i => hε.trans (hz.1 i),hz.2⟩
  let g := fun z : Coord n => (∏ i, z i)/(n.factorial:ℝ) *
    ((∏ i, c / max (z i) ε)^2 * φ (total z))
  have hc : Continuous g := by
    have hi : Continuous (fun z : Coord n => ∏ i, c / max (z i) ε) := by
      apply continuous_finsetProd
      intro i _
      exact continuous_const.div ((continuous_apply i).max continuous_const)
        (fun _ => (hε.trans_le (le_max_right ..)).ne')
    unfold g total
    fun_prop
  have he : (fun z : Coord n => density z * ((flat c ε n z).c^2 * φ (total z))) =
      S.indicator g := by
    ext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,density,indicator_of_mem (hs z hz)]
      have hh (i : Fin n) : flatFactor c ε (z i) = c / max (z i) ε := by
        rw [flatFactor,ite_eq_left (hz.1 i),max_eq_left (hz.1 i).le]
      simp only [flat,g,hh]
    · rw [indicator_of_notMem hz]
      by_cases ht : z ∈ simplex n
      · have hn : ¬ ∀ i, ε < z i := fun h => hz ⟨h,ht.2⟩
        obtain ⟨i,hi⟩ := not_forall.mp hn
        have h0 : (flat c ε n z).c = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (show flatFactor c ε (z i) = 0 by
            rw [flatFactor,ite_eq_right hi])
        simp [h0]
      · simp [density_zero ht]
  rw [he]
  exact (hc.integrableOn_Icc.mono_set (fun z hz => simplex_small z (hs z hz))).integrable_indicator hm

theorem flat_converges {c ε : ℝ} (hε : 0 < ε)
    {A : Payoff} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (he : ∀ (n : ℕ) (z : Coord n), z ∈ simplex n →
      A (flat c ε n z) (nextLayer (flat c ε) n z) = (flat c ε n z).c^2 * φ (total z)) :
    Converges (flat c ε) A := by
  have hi (n : ℕ) : level (flat c ε) A n =
      fun z => density z * ((flat c ε n z).c^2 * φ (total z)) := by
    ext z
    unfold level
    by_cases hz : z ∈ simplex n
    · rw [he n z hz]
    · simp [density_zero hz]
  constructor
  · intro n; rw [hi]; exact cutoff_integrable hε n hφ
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  have hle : (N:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hn))
  have hn' := (div_lt_iff₀ hε).mp (hN.trans_le hle)
  have h0 : level (flat c ε) A n = fun _ => 0 := by
    rw [hi]
    ext z
    by_cases hz : z ∈ simplex n
    · have hall : ¬ ∀ i, ε < z i := by
        intro h
        have hv : ∑ _i : Fin n, ε ≤ total z := Finset.sum_le_sum (fun i _ => (h i).le)
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
        linarith only [hn',hv,hz.2]
      obtain ⟨i,hi'⟩ := not_forall.mp hall
      have ht : (flat c ε n z).c = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (show flatFactor c ε (z i) = 0 by
          rw [flatFactor,ite_eq_right hi'])
      simp [ht]
    · simp [density_zero hz]
  simp [principal,h0]

theorem flat_mass_converges (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Converges (flat c ε) volumeMass := by
  apply flat_converges hε (φ := fun t => 1-t) (by fun_prop)
  intro n z _
  rw [volumeMass,flat_mass,mul_comm]

theorem flat_mass_positive (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < series (flat c ε) volumeMass := by
  apply (flat_mass_converges c hε).summable.tsum_pos _ 0
  · unfold principal
    rw [integral_unique]
    have hu : (volume : Measure (Coord 0)).real univ = 1 := by
      rw [Measure.real,volume_pi,Measure.pi_univ]
      simp
    rw [hu, one_smul, level, volumeMass, flat_mass]
    apply mul_pos (density_pos (by simp [simplex,total]))
    simp [flat,total]
  · intro n
    apply integral_nonneg
    intro z
    unfold level volumeMass
    by_cases hz : z ∈ simplex n
    · exact mul_nonneg (density_pos hz).le (mass_nonneg (flat_regular c ε z hz))
    · simp [density_zero hz]

theorem flat_paid (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Converges (flat c ε) (receive (paid c)) := by
  apply flat_converges hε (φ := fun t => t/c*(1-t)) (by fun_prop)
  intro n z _
  rw [receive,paid,flat_mass,(flat_symmetric c ε).index]
  split
  · rename_i ht; rw [ht]; ring
  · ring

end PoissonMaster.Schur
