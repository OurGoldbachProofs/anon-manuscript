module
public import DualSmaleMeanValue.DsmRoots
public import DualSmaleMeanValue.DsmSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

/-- The normalized polynomial with one fixed point of the critical set at one
and the other n critical points at reciprocal u. -/
def bimodal (n : ℕ) (u : ℂ) : ℂ[X] :=
  let q := prim ((1-X)*(1-C u*X)^n)
  q - C (q.eval 0)

lemma bimodal_der (n : ℕ) (u : ℂ) :
    (bimodal n u).derivative = (1-X)*(1-C u*X)^n := by
  unfold bimodal
  rw [map_sub,derivative_C,sub_zero]
  exact DFunLike.congr_fun (LinearMap.exists_rightInverse_of_surjective derivative
    (LinearMap.range_eq_top.mpr primitives)).choose_spec _

lemma bimodal_normal (n : ℕ) {u : ℂ} (hu : u ≠ 0) : Normal (bimodal n u) (n+2) := by
  refine ⟨?_,by simp [bimodal],by simp [bimodal_der]⟩
  have h := natDegree_derivative (p:=bimodal n u)
  have h1 : (1-X : ℂ[X]) ≠ 0 := by
    intro e
    have := congrArg (eval (0:ℂ)) e
    simp at this
  have h2 : (1-C u*X : ℂ[X]) ≠ 0 := by
    intro e
    have := congrArg (eval (0:ℂ)) e
    simp at this
  rw [bimodal_der,natDegree_mul h1 (pow_ne_zero _ h2),natDegree_pow,
    natDegree_sub_eq_right_of_natDegree_lt (by simp : (1:ℂ[X]).natDegree < X.natDegree),
    natDegree_sub_eq_right_of_natDegree_lt (by simp [natDegree_C_mul_X u hu]),
    natDegree_C_mul_X u hu,natDegree_X,mul_one] at h
  omega

lemma bimodal_points {n : ℕ} {u z : ℂ} (hn : 0 < n) (hu : u ≠ 0) :
    Crit (bimodal n u) z ↔ z = 1 ∨ z = u⁻¹ := by
  simp only [Crit,bimodal_der,eval_mul,eval_sub,eval_one,eval_pow,eval_C,eval_X,
    mul_eq_zero, pow_eq_zero_iff hn.ne',sub_eq_zero]
  rw [eq_comm (a:=1) (b:=z), eq_comm (a:=1) (b:=u*z), mul_comm u z,
    ← eq_div_iff hu,one_div]

lemma bimodal_first (n : ℕ) (u : ℂ) : (bimodal n u).eval 1 = diag n u := by
  rw [bimodal,eval_sub,eval_C]
  rfl

lemma area_affine (n : ℕ) (v : ℂ) :
    ((n:ℂ)+1)*((n:ℂ)+2)*area ((1-C v*X)*(1-X)^n) = (n:ℂ)+2-v := by
  have eq : (1-C v*X)*(1-X)^n = C (1-v)*(1-X)^n + C v*(1-X)^(n+1) := by
    rw [map_sub,map_one]; ring
  rw [eq,map_add,area_scale,area_scale]
  have h := area_at_one (n+1)
  rw [Nat.cast_succ] at h
  linear_combination ((n:ℂ)+2)*(1-v)*area_at_one n + ((n:ℂ)+1)*v*h

lemma bimodal_other (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    ((n:ℂ)+1)*((n:ℂ)+2)*((bimodal n u).eval u⁻¹/u⁻¹) = (n:ℂ)+2-u⁻¹ := by
  have h := area_der ((bimodal n u).comp (C u⁻¹ * X))
  rw [derivative_comp,derivative_C_mul,derivative_X,mul_one,area_scale,bimodal_der,
    mul_comp,sub_comp,one_comp,X_comp,pow_comp,sub_comp,one_comp,mul_comp,
    C_comp,X_comp,← mul_assoc (C u),← map_mul,mul_inv_cancel₀ hu,map_one,one_mul,
    eval_comp,eval_comp,eval_mul,eval_mul,eval_C,eval_C,eval_X,eval_X,mul_one,mul_zero,
    (bimodal_normal n hu).zero,sub_zero] at h
  rw [← h,mul_div_cancel_left₀ _ (inv_ne_zero hu)]
  exact area_affine _ _

theorem bimodal_sharp {n : ℕ} {u : ℂ} (hn : 0 < n) (hu : u ≠ 0) :
    Sharp (bimodal n u) (n+2) := by
  have h := bimodal_normal n hu
  by_cases e : 1 ≤ u⁻¹.re
  · apply supporting h hn ((bimodal_points hn hu).mpr (Or.inl rfl))
    intro a ha
    rcases (bimodal_points hn hu).mp ha with rfl | rfl
    · simp
    · simpa using e
  refine Or.inl ⟨_,inv_ne_zero hu,(bimodal_points hn hu).mpr (Or.inr rfl),?_⟩
  have hq := bimodal_other n hu
  have hl : (n:ℝ)+1 < ‖(n:ℂ)+2-u⁻¹‖ := by
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [sub_re,add_re,natCast_re,show (2:ℂ).re = 2 by norm_num]
    linarith
  rw [← hq,norm_mul,norm_mul,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by norm_cast,
    show ‖(n:ℂ)+2‖ = (n:ℝ)+2 by norm_cast,mul_assoc] at hl
  rw [div_lt_iff₀ (by positivity),mul_comm,Nat.cast_add,Nat.cast_two]
  exact lt_of_mul_lt_mul_left (by simpa using hl : ((n:ℝ)+1)*1 < _) (by positivity)

def NearestZero (d : ℕ) : Prop :=
  ∃ P : ℂ[X], Normal P d ∧ Crit P 1 ∧ P.eval 1 = 0 ∧
    (∀ z : ℂ, Crit P z → z ≠ 1 → 1 < ‖z‖) ∧ Large P d

theorem Located.wall {d x y : ℕ} (h : Located d x y) (hd : 3 ≤ d) :
    NearestZero d := by
  obtain ⟨w,_,hw,hn,e⟩ := h
  let n := d-2
  have hn' : 0 < n := by dsimp [n]; omega
  have hc : n+2=d := by dsimp [n]; omega
  have h1 := (bimodal_points hn' hn).mpr (Or.inl rfl)
  refine ⟨bimodal n w, hc ▸ bimodal_normal n hn, h1,
    (bimodal_first _ _).trans e, ?_,?_⟩
  · intro z hz he
    rw [((bimodal_points hn' hn).mp hz).resolve_left he,norm_inv]
    exact one_lt_inv₀ (norm_pos_iff.mpr hn) |>.mpr hw
  · have sh : Sharp (bimodal n w) d := hc ▸ bimodal_sharp hn' hn
    rcases sh with l | ⟨c,cn,eq⟩
    · exact l
    · have he := (bimodal_first n w).trans e
      rw [eq] at he h1
      have hq := model_value (by omega) cn h1
      rw [he,zero_div] at hq
      exact False.elim (one_div_ne_zero (by exact_mod_cast
        (show d ≠ 0 by omega) : (d:ℂ) ≠ 0) hq.symm)

theorem nearest_fails : NearestZero 10 ∧ NearestZero 11 ∧ NearestZero 12 :=
  ⟨zero_ten.wall (by decide),zero_eleven.wall (by decide),zero_twelve.wall (by decide)⟩

#print axioms bimodal_der
#print axioms bimodal_normal
#print axioms bimodal_points
#print axioms bimodal_first
#print axioms area_affine
#print axioms bimodal_other
#print axioms bimodal_sharp
#print axioms Located.wall
#print axioms nearest_fails

end DualSmaleMeanValue
