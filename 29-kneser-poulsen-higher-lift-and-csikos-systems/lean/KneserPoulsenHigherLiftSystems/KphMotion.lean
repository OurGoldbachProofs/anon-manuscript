import KneserPoulsenHigherLiftSystems.KphAlign
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def arc (p q : ι → E) (θ : ℝ) (i : ι) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (Real.cos θ • p i,Real.sin θ • q i)

theorem arc_smooth (p q : ι → E) (i : ι) (n : ℕ) :
    ContDiff ℝ n (fun θ => arc p q θ i) :=
  WithLp.contDiff_toLp.comp ((Real.contDiff_cos.smul contDiff_const).prodMk
    (Real.contDiff_sin.smul contDiff_const))

theorem arc_ends (p q : ι → E) (i : ι) :
    arc p q 0 i = WithLp.toLp 2 (p i,0) ∧
    arc p q (Real.pi/2) i = WithLp.toLp 2 (0,q i) := by
  simp [arc]

theorem arc_exact (p q : ι → E) (θ : ℝ) (i j : ι) :
    edm (arc p q θ) i j = mixTable p q (Real.sin θ ^ 2) i j := by
  unfold edm arc mixTable
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,
    ← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,edm]
  rw [show Real.cos θ ^ 2 = 1-Real.sin θ ^ 2 by linarith only [Real.sin_sq_add_cos_sq θ]]

theorem arc_contracts {p q : ι → E} (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (i j : ι) : AntitoneOn (fun θ => dist (arc p q θ i) (arc p q θ j))
      (Set.Icc 0 (Real.pi/2)) := by
  intro x hx y hy hxy
  have hπ := Real.pi_pos
  have h := Real.strictMonoOn_sin.monotoneOn
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hx.1],hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hy.1],hy.2⟩) hxy
  have hs := pow_le_pow_left₀
    (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])) h 2
  have hd : edm q i j ≤ edm p i j := by
    simp only [edm,← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hc i j)
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm]
  change edm (arc p q y) i j ≤ edm (arc p q x) i j
  rw [arc_exact,arc_exact]
  unfold mixTable
  linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hd)]

/-- The rotated arc takes values in the original space times the deviation span. -/
def spin (p q : ι → E) (U : Submodule ℝ E) (v : ι → U) (θ : ℝ) (i : ι) :
    WithLp 2 (E × U) :=
  WithLp.toLp 2 (((1+Real.cos θ)/2) • p i + ((1-Real.cos θ)/2) • q i,
    (Real.sin θ/2) • v i)

theorem spin_smooth (p q : ι → E) (U : Submodule ℝ E) (v : ι → U) (i : ι) (n : ℕ) :
    ContDiff ℝ n (fun θ => spin p q U v θ i) := by
  apply WithLp.contDiff_toLp.comp
  apply ContDiff.prodMk <;> fun_prop

theorem spin_ends (p q : ι → E) (U : Submodule ℝ E) (v : ι → U) (i : ι) :
    spin p q U v 0 i = WithLp.toLp 2 (p i,0) ∧
    spin p q U v Real.pi i = WithLp.toLp 2 (q i,0) := by
  norm_num [spin]

theorem spin_norm (x y : E) (θ : ℝ) :
    ‖((1+Real.cos θ)/2) • x + ((1-Real.cos θ)/2) • y‖^2 +
      (Real.sin θ/2)^2 * ‖x-y‖^2 =
      (1 - (1-Real.cos θ)/2) * ‖x‖^2 + (1-Real.cos θ)/2 * ‖y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow]
  rw [show Real.sin θ ^ 2 = 1-Real.cos θ ^ 2 by linarith only [Real.sin_sq_add_cos_sq θ]]
  ring

theorem spin_exact (p q : ι → E) (U : Submodule ℝ E) (v : ι → U)
    (hv : ∀ i, (v i : E) = p i - q i) (θ : ℝ) (i j : ι) :
    edm (spin p q U v θ) i j = mixTable p q ((1-Real.cos θ)/2) i j := by
  unfold edm spin
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd]
  have h : ‖v i - v j‖ = ‖(p i - p j) - (q i - q j)‖ := by
    change ‖(v i:E) - (v j:E)‖ = _
    rw [hv,hv,sub_sub_sub_comm]
  rw [add_sub_add_comm,← smul_sub,← smul_sub,← smul_sub,norm_smul (Real.sin θ/2),
    h,mul_pow,Real.norm_eq_abs,sq_abs]
  exact spin_norm (p i-p j) (q i-q j) θ

theorem smooth_defect_lift [FiniteDimensional ℝ E] [Fintype ι] (o : ι) (p q : ι → E) :
    ∃ (U : Submodule ℝ E) (z : ℝ → ι → WithLp 2 (E × U)),
      Module.finrank ℝ U ≤ defect o p q ∧
      (∀ i (n : ℕ), ContDiff ℝ n (fun θ => z θ i)) ∧
      ∀ θ i j, edm (z θ) i j = mixTable p q ((1-Real.cos θ)/2) i j := by
  obtain ⟨L,hL⟩ := align_defect (anchor o p) (anchor o q)
  let a := anchor o p
  let b := fun i => L (anchor o q i)
  let U := Submodule.span ℝ (Set.range fun i => a i-b i)
  let v (i : ι) : U := ⟨a i-b i,Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨U,spin a b U v,?_,spin_smooth a b U v,?_⟩
  · unfold defect
    rw [polar_edm,polar_edm]
    exact hL
  · intro θ i j
    rw [spin_exact a b U v (fun _ => rfl)]
    simp only [mixTable,a,b,edm,anchor,← map_sub,L.norm_map,sub_sub_sub_cancel_right]

end KneserPoulsenHigherLiftSystems
