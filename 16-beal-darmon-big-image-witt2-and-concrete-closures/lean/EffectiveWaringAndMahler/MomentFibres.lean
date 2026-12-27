import Mathlib
import EffectiveWaringAndMahler.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.MomentFibres

theorem spectrumBox (s d N : ℕ) (hN : 0 < N) :
    (Interfaces.spectrum s d N).card ≤ (s+1)^d * N^Interfaces.triangularWeight d := by
  let blocks := fun i : Fin d => Finset.range ((s+1)*N^(i.val+1))
  have hsub : Interfaces.spectrum s d N ⊆ Fintype.piFinset blocks := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Finset.mem_range.mpr ?_
    have ha : Interfaces.profile d x i ≤ ∑ _ : Fin s, N^(i.val+1) := by
      unfold Interfaces.profile Interfaces.sumAt
      apply Finset.sum_le_sum
      intro j _
      exact Nat.pow_le_pow_left (x j).isLt _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ha
    rw [add_mul,one_mul]
    exact ha.trans_lt (Nat.lt_add_of_pos_right (by positivity))
  apply (Finset.card_le_card hsub).trans
  rw [Fintype.card_piFinset]
  simp only [blocks,Finset.card_range,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,Interfaces.triangularWeight,
    le_refl]

theorem massOfProfiles (s d N : ℕ) :
    ∑ z ∈ Interfaces.spectrum s d N, Interfaces.multiplicityAt s d N z = N^s := by
  unfold Interfaces.multiplicityAt
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have h : ∀ x : Fin s → Fin N, Interfaces.profile d x ∈ Interfaces.spectrum s d N :=
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  simp only [h,Finset.filter_true,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]

theorem energyBound (s d N : ℕ) :
    (N^s)^2 ≤ (Interfaces.spectrum s d N).card * Interfaces.vinogradovCount s d N := by
  have h := sq_sum_le_card_mul_sum_sq (s := Interfaces.spectrum s d N)
    (f := Interfaces.multiplicityAt s d N)
  rw [massOfProfiles,Nat.cast_id] at h
  exact h

def forgetTop {d : ℕ} (z : Fin (d+1) → ℕ) (j : Fin d) : ℕ := z j.castSucc

theorem restrictedProfile {s d N : ℕ} {z : Fin (d+1) → ℕ}
    (h : z ∈ Interfaces.spectrum s (d+1) N) :
    forgetTop z ∈ Interfaces.spectrum s d N := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem lastDetermines {d : ℕ} {x y : Fin (d+1) → ℕ} (h : forgetTop x = forgetTop y)
    (ht : x (Fin.last d) = y (Fin.last d)) : x = y := by
  funext i
  exact Fin.lastCases (motive := fun j => x j = y j) ht (fun j => congrFun h j) i

/-- Exactly h rows of positive integers. The function `sumAt` shifts each
entry by one before taking powers. -/
def tarryRows (d h s : ℕ) : Prop :=
  ∃ N : ℕ, ∃ x : Fin h → Fin s → Fin N,
    (∀ i j, Interfaces.profile d (x i) = Interfaces.profile d (x j)) ∧
    Function.Injective (fun i => Interfaces.sumAt (x i) (d+1))

theorem extractRows (d h s N : ℕ)
    (hsize : (Interfaces.spectrum s d N).card * h < (Interfaces.spectrum s (d+1) N).card) :
    tarryRows d h s := by
  classical
  obtain ⟨z,_,hz⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun _ h => restrictedProfile h) hsize
  let T := (Interfaces.spectrum s (d+1) N).filter (fun u => forgetTop u = z)
  have hh : Fintype.card (Fin h) ≤ Fintype.card T := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hz.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  have he : ∀ i, (e i).val ∈ Interfaces.spectrum s (d+1) N ∧ forgetTop (e i).val = z :=
    fun i => Finset.mem_filter.mp (e i).property
  have hw : ∀ i, ∃ x : Fin s → Fin N, Interfaces.profile (d+1) x = (e i).val := by
    intro i
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (he i).1
    exact ⟨x,hx⟩
  choose x hx using hw
  have hlow (i : Fin h) : Interfaces.profile d (x i) = z :=
    (congrArg forgetTop (hx i)).trans (he i).2
  refine ⟨N,x,fun i j => (hlow i).trans (hlow j).symm,?_⟩
  intro i j hij
  apply e.injective
  apply Subtype.ext
  rw [← hx i,← hx j]
  exact lastDetermines ((hlow i).trans (hlow j).symm) hij

theorem sizeGain {s K H N J : ℕ} {C : ℝ}
    (hs : s = K+1) (hp : 0 < N)
    (hlarge : H*C < Real.sqrt N)
    (hj : (J:ℝ) ≤ C * (N:ℝ)^s * (N:ℝ)^((1:ℝ)/2)) :
    H*N^K*J < (N^s)^2 := by
  rw [← Real.sqrt_eq_rpow] at hj
  have pn : (0:ℝ) < N := by positivity
  have ht : (H:ℝ)*N^K*J < ((N:ℝ)^s)^2 := by
    calc
      _ ≤ H*(N:ℝ)^K*(C * (N:ℝ)^s * Real.sqrt N) := by gcongr
      _ = (H*C)*(Real.sqrt N * (N:ℝ)^K * (N:ℝ)^s) := by ring
      _ < Real.sqrt N * (Real.sqrt N * (N:ℝ)^K * (N:ℝ)^s) :=
        mul_lt_mul_of_pos_right hlarge (by positivity)
      _ = _ := by
        rw [← mul_assoc,← mul_assoc,← sq,Real.sq_sqrt pn.le,hs,pow_succ]
        ring
  exact_mod_cast ht

theorem tarryTransfer (vm : Interfaces.VinogradovMeanValue) (d h : ℕ) :
    tarryRows d h (Interfaces.triangularWeight d+1) := by
  let s := Interfaces.triangularWeight d+1
  have hs : s ≤ Interfaces.triangularWeight (d+1) := by
    rw [Interfaces.weightNext]; unfold s; omega
  obtain ⟨C,hc,hj⟩ := vm.diagonal s (d+1) (by omega) (by unfold s;omega) hs
    (1/2) (by norm_num)
  let H := (s+1)^d * h
  obtain ⟨N,hN⟩ := exists_nat_gt ((H*C)^2)
  have hp : 0 < N := by exact_mod_cast lt_of_le_of_lt (sq_nonneg _) hN
  have hl : H*C < Real.sqrt N := (Real.lt_sqrt (by positivity)).mpr hN
  have hg := sizeGain (K := Interfaces.triangularWeight d) (s := s) rfl hp hl (hj N hp)
  apply extractRows d h s N
  by_contra! hn
  apply hg.not_ge
  refine (energyBound s (d+1) N).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ (Interfaces.spectrum s d N).card * h := hn
    _ ≤ ((s+1)^d * N^Interfaces.triangularWeight d) * h := Nat.mul_le_mul_right _ (spectrumBox _ _ _ hp)
    _ = _ := by unfold H; ring

end EffectiveWaringAndMahler.MomentFibres

#print axioms EffectiveWaringAndMahler.MomentFibres.spectrumBox
#print axioms EffectiveWaringAndMahler.MomentFibres.massOfProfiles
#print axioms EffectiveWaringAndMahler.MomentFibres.energyBound
#print axioms EffectiveWaringAndMahler.MomentFibres.restrictedProfile
#print axioms EffectiveWaringAndMahler.MomentFibres.lastDetermines
#print axioms EffectiveWaringAndMahler.MomentFibres.extractRows
#print axioms EffectiveWaringAndMahler.MomentFibres.sizeGain
#print axioms EffectiveWaringAndMahler.MomentFibres.tarryTransfer
