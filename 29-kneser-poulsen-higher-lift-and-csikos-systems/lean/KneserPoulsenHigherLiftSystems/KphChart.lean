import KneserPoulsenHigherLiftSystems.KphEndpoint
import KneserPoulsenHigherLiftSystems.KphRegion
import KneserPoulsenHigherLiftSystems.KphPower
import Mathlib.Analysis.InnerProductSpace.ProdL2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

abbrev Ambient (l : ℕ) := WithLp 2 (WithLp 2 (R3 × R3) × EuclideanSpace ℝ (Fin l))

def site (l : ℕ) (u v : ℝ) (i : Fin 9) : Ambient l :=
  WithLp.toLp 2 (WithLp.toLp 2 (u • vec (P i), v • vec (Q i)),0)

def point {l : ℕ} (u v : ℝ) (x : X) (z : EuclideanSpace ℝ (Fin l)) : Ambient l :=
  WithLp.toLp 2 (WithLp.toLp 2
    (vec (x 1/u,x 2/u,x 3/u),vec (-2*x 1/v,x 4/v,x 5/v)),z)

theorem coord_square {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    (a/u-u*b)^2 = a^2/u^2 + u^2*b^2 - 2*b*a := by
  field_simp
  ring

theorem vec_scaled {u : ℝ} (hu : 0 < u) (a b c : ℝ) (p : V) :
    ‖vec (a/u,b/u,c/u)-u • vec p‖^2 =
    (a^2+b^2+c^2)/u^2 + u^2*sq p - 2*(p.1*a+p.2.1*b+p.2.2*c) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [vec,Real.norm_eq_abs,sq_abs,coord_square hu,sq]
  ring

variable {l : ℕ} {u v : ℝ} {x : X}

theorem site_distance {l : ℕ} (u v : ℝ) (i j : Fin 9) :
    dist (site l u v i) (site l u v j) ^ 2 =
    u^2*sq (P i-P j) + v^2*sq (Q i-Q j) := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
  simp only [site,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,
    sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
    WithLp.prod_norm_sq_eq_of_L2,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [← dist_eq_norm,vec_sq]

theorem chart_power (hu : 0 < u) (hv : 0 < v) (hp : u^2 = 1-x 0) (hq : v^2 = x 0)
    (e : ℝ) (z : EuclideanSpace ℝ (Fin l)) (i : Fin 9) :
    power (site l u v i) (weights e i) (point u v x z) =
      ‖z‖^2 - room x + gap e x i := by
  rw [power,WithLp.prod_norm_sq_eq_of_L2]
  simp only [point,site,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,
    sub_zero,WithLp.prod_norm_sq_eq_of_L2,vec_scaled hu,vec_scaled hv,hp,hq]
  unfold room cost gap
  ring

def wall (u v e s : ℝ) (y : Ambient l) :=
  let f := fun i => power (site l u v i) (weights e i) y
  f 0 = f 1 ∧ f 0 ≤ s ∧ ∀ i, 0 ≤ e*(f i-f 0)

theorem chart_wall (hu : 0 < u) (hv : 0 < v) (hp : u^2 = 1-x 0) (hq : v^2 = x 0)
    (e s : ℝ) (z : EuclideanSpace ℝ (Fin l)) :
    wall u v e s (point u v x z) ↔ x ∈ region e ∧ ‖z‖^2 ≤ room x+s := by
  have a : gap e x 0 = 0 := by rw [gap_eq_slack]; rfl
  have b : gap e x 1 = 0 := by rw [gap_eq_slack]; rfl
  simp only [wall,chart_power hu hv hp hq,a,b,add_zero,add_sub_cancel_left,
    true_and,sub_le_iff_le_add,region,Set.mem_ofPred_eq]
  rw [and_comm,add_comm s]

theorem axial_plane (u v e : ℝ) (y : Ambient l) :
    power (site l u v 0) (weights e 0) y - power (site l u v 1) (weights e 1) y =
      -16*u*y.fst.fst 0-8*v*y.fst.snd 0 := by
  unfold power
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  simp only [site,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,
    WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num [vec,P,Q,weights,Real.norm_eq_abs,sq_abs]
  ring

/-- Every point on the apex bisector has the displayed coordinates. -/
theorem chart_onto (hu : 0 < u) (hv : 0 < v) (e : ℝ) (y : Ambient l)
    (hy : power (site l u v 0) (weights e 0) y = power (site l u v 1) (weights e 1) y) :
    ∃ x : X, x 0 = v^2 ∧ point u v x y.snd = y := by
  let a := y.fst.fst
  let b := y.fst.snd
  have hh := axial_plane u v e y
  rw [hy,sub_self] at hh
  have hz : -(2 * (u*a 0)) / v = b 0 := by
    apply (div_eq_iff hv.ne').mpr
    unfold a b
    linarith only [hh]
  refine ⟨![v^2,u*a 0,u*a 1,u*a 2,v*b 1,v*b 2],rfl,?_⟩
  have ha : vec (a 0,a 1,a 2) = a := by ext i; fin_cases i <;> rfl
  have hb : vec (b 0,b 1,b 2) = b := by ext i; fin_cases i <;> rfl
  norm_num [point,hz,mul_div_cancel_left₀ _ hu.ne',mul_div_cancel_left₀ _ hv.ne',ha,hb]
  rfl

theorem apex_length (l : ℕ) (u v : ℝ) :
    dist (site l u v 0) (site l u v 1) ^ 2 = 64*u^2 + 16*v^2 := by
  rw [site_distance]
  norm_num [P,Q,sq]
  ring

/-- Orthogonal chart columns have lengths speed, 1/u, 1/u, 1/v, 1/v,
and one in every free coordinate. -/
theorem density (hu : 0 < u) (hv : 0 < v) (hp : u^2 = 1-x 0) (hq : v^2 = x 0)
    {length : ℝ} (hl : 0 < length) (hd : length^2 = 64*u^2 + 16*v^2) :
    Real.sqrt (1/u^2 + 4/v^2) / (u^2*v^2*length) = jac x := by
  have he : Real.sqrt (1/u^2 + 4/v^2) = length / (4*u*v) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,hd]
    field_simp
    ring
  have ht : x 0*(1-x 0) = (u*v)^2 := by rw [mul_pow,hp,hq,mul_comm]
  have hr : ((u*v)^2)^(3/2:ℝ) = (u*v)^3 := by
    rw [← Real.rpow_natCast_mul (by positivity),show (↑(2:ℕ):ℝ)*(3/2) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [he,jac,ht,hr]
  field_simp

end Nine

end KneserPoulsenHigherLiftSystems
