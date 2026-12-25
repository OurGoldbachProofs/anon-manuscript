import PoissonMaster.SchurBudget
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

/-- Labelled jump coordinates. The density includes the symmetry factor. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

def total {n : ℕ} (z : Coord n) := ∑ i, z i

def simplex (n : ℕ) := {z : Coord n | (∀ i, 0 < z i) ∧ total z < 1}

def density {n : ℕ} (z : Coord n) :=
  (simplex n).indicator (fun y => (∏ i, y i)/(n.factorial:ℝ)) z

def insert {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Coord n) : Coord (n+1) :=
  Fin.insertNth (α := fun _ => ℝ) i x z

theorem total_insert {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Coord n) :
    total (insert i x z) = total z+x := by
  rw [total, Fin.sum_univ_succAbove _ i]
  simp only [total,insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,add_comm]

theorem insert_mem {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Coord n) :
    insert i x z ∈ simplex (n+1) ↔ z ∈ simplex n ∧ x ∈ Ioo 0 (1-total z) := by
  simp only [simplex,mem_ofPred_eq,mem_Ioo,total_insert]
  simp only [Fin.forall_iff_succAbove i,insert,
    Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨hx,hz⟩,ht⟩
    exact ⟨⟨hz,by linarith⟩,hx,by linarith⟩
  · rintro ⟨⟨hz,_⟩,hx,ht⟩
    exact ⟨⟨hx,hz⟩,by linarith⟩

theorem density_pos {n : ℕ} {z : Coord n} (hz : z ∈ simplex n) : 0 < density z := by
  unfold density
  rw [indicator_of_mem hz]
  exact div_pos (Finset.prod_pos fun i _ => hz.1 i) (by positivity)

theorem density_zero {n : ℕ} {z : Coord n} (hz : z ∉ simplex n) : density z = 0 := by
  unfold density; rw [indicator_of_notMem hz]

theorem density_insert {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Coord n)
    (hz : z ∈ simplex n) (hx : x ∈ Ioo 0 (1-total z)) :
    density (insert i x z) = density z * x / ((n:ℝ)+1) := by
  unfold density
  rw [indicator_of_mem ((insert_mem i x z).mpr ⟨hz,hx⟩), indicator_of_mem hz,
    Fin.prod_univ_succAbove _ i, Nat.factorial_succ]
  simp only [insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  field_simp

def marked {n : ℕ} (ψ : Coord (n+1) → ℝ) (i : Fin (n+1)) (z : Coord (n+1)) :=
  z i/total z * (density z * ψ z)

theorem total_pos {n : ℕ} {z : Coord (n+1)} (hz : z ∈ simplex (n+1)) :
    0 < total z := Finset.sum_pos (fun i _ => hz.1 i) Finset.univ_nonempty

theorem marked_int {n : ℕ} {ψ : Coord (n+1) → ℝ} (hi : Integrable (fun z => density z * ψ z))
    (i : Fin (n+1)) : Integrable (marked ψ i) := by
  have hm : Measurable (fun z : Coord (n+1) => z i / total z) := by unfold total; fun_prop
  refine hi.mono (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with z
  by_cases hz : z ∈ simplex (n+1)
  · have hp := total_pos hz
    have hx : z i ≤ total z :=
      Finset.single_le_sum (fun j _ => (hz.1 j).le) (Finset.mem_univ i)
    unfold marked
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hz.1 i).le hp.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr hx)
  · simp only [marked,density_zero hz,zero_mul,mul_zero,le_refl]

theorem marked_sum {n : ℕ} (ψ : Coord (n+1) → ℝ) (z : Coord (n+1)) :
    ∑ i, marked ψ i z = density z * ψ z := by
  by_cases hz : z ∈ simplex (n+1)
  · exact deletion_sum z (total z) (total_pos hz) rfl (density z * ψ z)
  simp [marked,density_zero hz]

def incoming {n : ℕ} (ψ : Coord (n+1) → ℝ) (z : Coord n) :=
  density z * (∫ x in 0..(1-total z), x^2/(total z+x) * ψ (insert 0 x z))

theorem marked_section {n : ℕ} {ψ : Coord (n+1) → ℝ}
    (hs : ∀ (i : Fin (n+1)) (x : ℝ) (z : Coord n), ψ (insert i x z) = ψ (insert 0 x z))
    (i : Fin (n+1)) (z : Coord n) :
    (∫ x : ℝ, (((n:ℝ)+1) * marked ψ i (insert i x z))) = incoming ψ z := by
  by_cases hz : z ∈ simplex n
  · have he : (fun x => (((n:ℝ)+1) * marked ψ i (insert i x z))) =
        (Ioo 0 (1-total z)).indicator
          (fun x => density z * (x^2/(total z+x) * ψ (insert 0 x z))) := by
      ext x
      by_cases hx : x ∈ Ioo 0 (1-total z)
      · rw [indicator_of_mem hx,marked,total_insert,density_insert _ _ _ hz hx,hs i x z,
          show insert i x z i = x from Fin.insertNth_apply_same (α := fun _ => ℝ) i x z]
        have h₀ : 0 < (n:ℝ)+1 := by positivity
        field_simp
      · have hmem : insert i x z ∉ simplex (n+1) := by rw [insert_mem]; simp [hx]
        rw [indicator_of_notMem hx,marked,density_zero hmem,zero_mul,mul_zero,mul_zero]
    rw [he, integral_indicator measurableSet_Ioo, integral_const_mul, incoming,
      setIntegral_congr_set Ioo_ae_eq_Ioc,intervalIntegral.integral_of_le (sub_nonneg.mpr hz.2.le)]
  · have he (x : ℝ) : marked ψ i (insert i x z) = 0 := by
      have hmem : insert i x z ∉ simplex (n+1) := by rw [insert_mem]; simp [hz]
      rw [marked,density_zero hmem,zero_mul,mul_zero]
    simp [he,incoming,density_zero hz]

theorem marked_integral {n : ℕ} {ψ : Coord (n+1) → ℝ}
    (hs : ∀ (i : Fin (n+1)) (x : ℝ) (z : Coord n), ψ (insert i x z) = ψ (insert 0 x z))
    (hi : Integrable (fun z => density z * ψ z)) (i : Fin (n+1)) :
    Integrable (incoming ψ) ∧ ((n:ℝ)+1)*(∫ z, marked ψ i z) = ∫ z, incoming ψ z := by
  let f : ℝ × Coord n → ℝ := fun u => ((n:ℝ)+1) * marked ψ i (insert i u.1 u.2)
  have hvolume := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have hf : Integrable f (volume.prod volume) :=
    hvolume.integrable_comp_of_integrable ((marked_int hi i).const_mul ((n:ℝ)+1))
  have he : (fun z => ∫ x, f (x,z)) = incoming ψ := funext (marked_section hs i)
  constructor
  · rw [← he]; exact hf.integral_prod_right
  · rw [← integral_const_mul, ← hvolume.integral_comp', ← he, ← integral_prod_symm f hf]
    rfl

theorem simplex_deletion {n : ℕ} {ψ : Coord (n+1) → ℝ}
    (hs : ∀ (i : Fin (n+1)) (x : ℝ) (z : Coord n), ψ (insert i x z) = ψ (insert 0 x z))
    (hi : Integrable (fun z => density z * ψ z)) :
    Integrable (incoming ψ) ∧ (∫ z, incoming ψ z) = ∫ z, density z * ψ z := by
  refine ⟨(marked_integral hs hi 0).1, ?_⟩
  have he : (fun z => density z * ψ z) = fun z => ∑ i, marked ψ i z :=
    funext (fun z => (marked_sum ψ z).symm)
  rw [he,integral_finsetSum _ (fun i _ => marked_int hi i)]
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
  rw [Finset.mul_sum]
  simp only [(marked_integral hs hi _).2,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end PoissonMaster.Schur
