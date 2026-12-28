import KneserPoulsenHigherLiftSystems.KphGate
import KneserPoulsenHigherLiftSystems.KphDifference
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

theorem closed_region (e : ℝ) : IsClosed (region e) := by
  unfold region
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_le continuous_const (by unfold gap; fun_prop)

theorem compact_region {e : ℝ} (he : Side e) : IsCompact (region e) := by
  refine (isCompact_Icc (a := fun _ : Fin 6 => (-4:ℝ)) (b := fun _ => 4)).of_isClosed_subset
    (closed_region e) ?_
  intro x hx
  obtain ⟨t,u,a,b,c,f,g⟩ := coordinates he hx
  simp only [abs_le] at a b c f g
  constructor <;> intro i <;> fin_cases i <;> norm_num <;> linarith

def core (e : ℝ) : Set X :=
  {x | ∀ i : Fin 9, 0 < e * gap e x i + (if i < 2 then 1 else 0)}

theorem core_open (e : ℝ) : IsOpen (core e) := by
  unfold core
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const (by unfold gap; fun_prop)

theorem core_subset (e : ℝ) : core e ⊆ region e := by
  intro x hx i
  by_cases hi : i < 2
  · rw [gap_eq_slack]
    fin_cases i <;> norm_num at hi <;> norm_num [slack]
  · have h := hx i
    rw [ite_eq_right hi,add_zero] at h
    exact h.le

theorem core_nonempty {e : ℝ} (he : Side e) : (core e).Nonempty := by
  refine ⟨![1/2-e/60000,0,0,0,0,0], ?_⟩
  intro i
  rw [gap_eq_slack]
  rcases he with rfl | rfl <;> fin_cases i <;> norm_num [slack]

theorem region_volume_pos {e : ℝ} (he : Side e) :
    0 < MeasureTheory.volume (region e) :=
  lt_of_lt_of_le ((core_open e).measure_pos _ (core_nonempty he))
    (MeasureTheory.measure_mono (core_subset e))

/-- Squared norm in the six active coordinates after solving the bisector. -/
def cost (x : X) : ℝ :=
  (x 1^2+x 2^2+x 3^2)/(1-x 0) + (4*x 1^2+x 4^2+x 5^2)/x 0

def room (x : X) : ℝ := 256 - (16-12*x 0) - cost x

def jac (x : X) : ℝ := 1 / (4 * (x 0*(1-x 0)) ^ (3/2:ℝ))

theorem cost_bound {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e) :
    cost x ≤ 5163/80 := by
  obtain ⟨t,u,a,b,c,f,g⟩ := coordinates he hx
  have a' := sq_le_sq' (abs_le.mp a).1 (abs_le.mp a).2
  have b' := sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
  have c' := sq_le_sq' (abs_le.mp c).1 (abs_le.mp c).2
  have f' := sq_le_sq' (abs_le.mp f).1 (abs_le.mp f).2
  have g' := sq_le_sq' (abs_le.mp g).1 (abs_le.mp g).2
  have l : (x 1^2+x 2^2+x 3^2)/(1-x 0) ≤ 7503/400 := by
    rw [div_le_iff₀ (by linarith only [u] : 0 < 1-x 0)]
    linarith only [a',b',c',u]
  have r : (4*x 1^2+x 4^2+x 5^2)/x 0 ≤ 2289/50 := by
    rw [div_le_iff₀ (by linarith only [t] : 0 < x 0)]
    linarith only [a',f',g',t]
  unfold cost
  linarith only [l,r]

theorem room_bound {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e) :
    175 < room x := by
  unfold room
  linarith only [cost_bound he hx,(coordinates he hx).1]

theorem time_interior {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e) :
    0 < x 0 ∧ 0 < 1-x 0 := by
  obtain ⟨l,u,-⟩ := coordinates he hx
  constructor <;> linarith

theorem jac_pos {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e) : 0 < jac x := by
  have ht := time_interior he hx
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos ht.1 ht.2) _))

theorem room_cont {e : ℝ} (he : Side e) : ContinuousOn room (region e) := by
  have c (i : Fin 6) : ContinuousOn (fun x : X => x i) (region e) :=
    (continuous_apply i).continuousOn
  have d (r : ℝ) : ContinuousOn (fun _ : X => r) (region e) := continuousOn_const
  have h := (d 256).sub ((d 16).sub ((d 12).mul (c 0)))
  have a := (((c 1).pow 2).add ((c 2).pow 2)).add ((c 3).pow 2)
  have b := (((d 4).mul ((c 1).pow 2)).add ((c 4).pow 2)).add ((c 5).pow 2)
  have t := c 0
  have u := (d 1).sub t
  exact h.sub ((a.div u (fun _ hx => (time_interior he hx).2.ne')).add
    (b.div t (fun _ hx => (time_interior he hx).1.ne')))

theorem jac_cont {e : ℝ} (he : Side e) : ContinuousOn jac (region e) := by
  unfold jac
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.mul continuousOn_const
    exact ContinuousOn.rpow_const (by fun_prop) (fun _ _ => Or.inr (by norm_num))
  · intro x hx
    have ht := time_interior he hx
    exact (mul_pos (by norm_num : (0:ℝ) < 4)
      (Real.rpow_pos_of_pos (mul_pos ht.1 ht.2) (3/2:ℝ))).ne'

end Nine

end KneserPoulsenHigherLiftSystems
