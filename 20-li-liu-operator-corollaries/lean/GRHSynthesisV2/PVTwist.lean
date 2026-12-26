module

/- The projection argument adapts GRHCanon.PrimeProjection and PrimeTwist (Apache-2.0). -/
public import GRHSynthesisV2.PVArc
public import GRHSynthesis.PolyaVinogradov

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.MV
noncomputable section
set_option maxHeartbeats 1000000
open GRHPillars GRHPillars.Ar GRHApplications Finset Real GRHCanon.MV
open scoped Classical
variable {q M N Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

open GRHPillars.Sharp
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def weight (p : ℕ) : ℂ := vonMangoldt p

theorem prime_arc (hg : PrimitiveGRH) (hχ : χ ≠ 1)
    {Z T β : ℝ} (hx : 100 ≤ (Y:ℝ)) (hL : 40 ≤ L Y) (hz : Y ≤ Z) (hq : (q:ℝ) ≤ Z^2)
    (hT : 1 ≤ T) (htu : T ≤ Y) (ha : Y ≤ M) (hb : M ≤ 2*Y)
    (hβ : 8*|β| *Y ≤ T) :
    ‖∑ p ∈ (Ioc Y M).filter Nat.Prime, χ p * weight p * phase (p*β)‖ ≤
      2610 * L Y^2 * L Z * √Y * √T := by
  have hl := arc_bound hg hx hL hT htu hz hq χ (Nat.cast_le.mpr ha : (Y:ℝ) ≤ M)
    (by exact_mod_cast hb) hβ
  simp only [Nat.floor_natCast,charCoeff,ite_eq_right hχ,sub_zero] at hl
  let f (p : ℕ) := χ p * weight p * phase (p*β)
  have he := sum_filter_add_sum_filter_not (Ioc Y M) Nat.Prime f
  change ‖∑ p ∈ Ioc Y M, f p‖ ≤ _ at hl
  rw [← he] at hl
  have hm : 1 ≤ (M:ℝ) := by linarith [show (Y:ℝ) ≤ M from Nat.cast_le.mpr ha]
  have hi : ‖∑ p ∈ (Ioc Y M).filter (fun p => ¬ p.Prime), f p‖ ≤ 2 * √M * log M := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (Chebyshev.psi_sub_theta_le hm))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le Y) le_rfl))
      (fun _ _ _ => vonMangoldt_nonneg))
    intro p _
    unfold f weight
    rw [norm_mul,norm_phase,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
  have hs : √(M:ℝ) ≤ 2 * √Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [show (M:ℝ) ≤ 2*Y by exact_mod_cast hb]
  have hm' : log M ≤ L Y := log_le_log (by linarith)
    (by linarith [show (M:ℝ) ≤ 2*Y by exact_mod_cast hb] : (M:ℝ) ≤ 3*Y)
  have hp : L Y ≤ L Y^2 * L Z * √T := by
    have := one_L (show 8 ≤ Z by linarith)
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ L Y) (show 1 ≤ 2 by decide) |>.trans
      (le_mul_of_one_le_right (by positivity) this) |>.trans
      (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hT))) |>.trans' (pow_one _).ge
  have he' := hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
    (hm'.trans hp) (log_natCast_nonneg _) (by positivity))
  change ‖∑ p ∈ (Ioc Y M).filter Nat.Prime, f p‖ ≤ _
  have hn := norm_sub_le (∑ p ∈ Ioc Y M, f p) (∑ p ∈ (Ioc Y M).filter (fun p => ¬ p.Prime), f p)
  rw [← he, add_sub_cancel_right] at hn
  linarith only [hn,hl,he',norm_nonneg (∑ p ∈ (Ioc Y M).filter Nat.Prime, f p)]

def scale (near : Bool) (y : ℝ) := if near then (1:ℝ) else √y

theorem approx (near : Bool) (hx : 100 ≤ (Y:ℝ)) (α : ℝ)
    (hα : near → 2*|α| *Y ≤ 1) :
    ∃ (r b : ℕ) (k : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ 4 * scale near Y ∧ b < r ∧
      8 * |α - (b:ℝ)/r - k| * Y ≤ 4 * scale near Y / r := by
  cases near
  · let Q := ⌈√(Y:ℝ)⌉₊
    have hh : √(Y:ℝ) ≤ Q := Nat.le_ceil _
    have hh' : 1 ≤ √(Y:ℝ) := one_le_sqrt.mpr (by linarith)
    have hQ : 1 ≤ Q := by exact_mod_cast hh'.trans hh
    obtain ⟨r,b,k,hr,hu,hb,hβ⟩ := Farey.approximate α hQ
    refine ⟨r,b,k,hr,?_,mem_range.mp (mem_filter.mp hb).1,?_⟩
    · simp only [scale,Bool.false_eq_true,↓reduceIte]
      have h : (Q:ℝ) < √Y+1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [h,hh',show (r:ℝ) ≤ 2*Q by exact_mod_cast hu]
    · simp only [scale,Bool.false_eq_true,↓reduceIte]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by norm_num))
        (Nat.cast_nonneg Y)).trans ?_
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hh (sqrt_nonneg Y), mul_self_sqrt (Nat.cast_nonneg (α := ℝ) Y)]
  · exact ⟨1,0,0,le_rfl,by norm_num [scale],by decide,by
      norm_num [scale]; linarith only [hα rfl]⟩

theorem prime_twist (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (near : Bool)
    (hx : 100 ≤ (Y:ℝ)) (hL : 40 ≤ L Y) (hy : Y ≤ q) (ha : Y ≤ M) (hb : M ≤ 2*Y)
    (α : ℝ) (hα : near → 2*|α| *Y ≤ 1) :
    ‖∑ p ∈ (Ioc Y M).filter Nat.Prime, χ p * weight p * phase (p*α)‖ ≤
      5300 * L Y^2 * L q * √Y * √(scale near Y) := by
  obtain ⟨r,b,k,hr,hu,hb',hβ⟩ := approx near hx α hα
  let D := scale near Y
  let T := 4*D/r
  let β := α - (b:ℝ)/r - k
  have hD : 1 ≤ D ∧ D ≤ √(Y:ℝ) := by
    have h : 1 ≤ √(Y:ℝ) := one_le_sqrt.mpr (by linarith)
    unfold D scale
    split <;> simp only [le_refl, h, and_self]
  have hd : 4*D < Y := by
    have hs : 10 ≤ √(Y:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    nlinarith only [hD.2,hs,sq_sqrt (Nat.cast_nonneg Y)]
  have hrq : r < q := (show r < Y by exact_mod_cast hu.trans_lt hd).trans_le hy
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hT : 1 ≤ T := (one_le_div (by positivity)).mpr hu
  have htu : T ≤ Y := (div_le_self (by linarith [hD.1] : 0 ≤ 4*D)
    (Nat.one_le_cast.mpr hr)).trans hd.le
  let S := (Ioc Y M).filter Nat.Prime
  let f (p : ℕ) := χ p * weight p * phase (p*β)
  have he (p : ℕ) : χ p * weight p * phase (p*α) = f p * phase (p*((b:ℝ)/r)) := by
    unfold f β
    rw [mul_assoc (χ p * weight p),← phase_plus,← mul_add,show (α - (b:ℝ)/r - k) + (b:ℝ)/r = α-k by ring,
      mul_sub,show (p:ℝ)*k = ((↑p * k : ℤ) : ℝ) by push_cast; rfl,Farey.phase_shift]
  have hq : 1 ≤ L q := one_L (show 8 ≤ (q:ℝ) by linarith [show (Y:ℝ) ≤ q from Nat.cast_le.mpr hy])
  have proj : ‖∑ p ∈ S.filter (fun p => p.Coprime r), f p * phase (p*((b:ℝ)/r))‖ ≤
      √r * (2610 * L Y^2 * L q * √Y * √T) := by
    apply projection _ f hb' (fun _ hp _ => (mem_filter.mp hp).2) (by positivity)
    intro ψ
    refine le_trans ?_ (prime_arc hg (joint_ne hχ hrq ψ) hx hL (Nat.cast_le.mpr hy)
      (by push_cast; rw [sq]; gcongr) hT htu ha hb hβ)
    apply le_of_eq
    congr 1
    refine Eq.trans (sum_subset (filter_subset _ _) (fun p hp hn => ?_)) ?_
    swap
    · refine sum_congr rfl fun p _ => ?_
      rw [joint_apply]
      unfold f β
      ring
    have hc : ¬ p.Coprime r := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p r).mp hc),mul_zero]
  have bad : ‖∑ p ∈ S.filter (fun p => ¬ p.Coprime r), f p * phase (p*((b:ℝ)/r))‖ = 0 := by
    have hd' : r ≤ Y := by exact_mod_cast (hu.trans hd.le)
    have hn : S.filter (fun p => ¬ p.Coprime r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp,hn⟩ := mem_filter.mp hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      rw [hp.coprime_iff_not_dvd,not_not] at hn
      exact (mem_Ioc.mp hm).1.not_ge ((Nat.le_of_dvd hr hn).trans hd')
    rw [hn,sum_empty,norm_zero]
  simp_rw [he]
  change ‖∑ p ∈ S, f p * phase (p*((b:ℝ)/r))‖ ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun p => p.Coprime r)]
  refine (norm_add_le _ _).trans ((add_le_add proj bad.le).trans ?_)
  have hs : √(r:ℝ)*√T = 2 * √D := by
    rw [← Real.sqrt_mul (by positivity),show (r:ℝ)*T = 4*D by unfold T; field_simp,
      Real.sqrt_mul (by norm_num)]
    norm_num
  calc
    _ = 5220 * L Y^2 * L q * √Y * √D := by
      linear_combination 2610 * L Y^2 * L q * √Y * hs
    _ ≤ _ := by unfold D; gcongr; norm_num

end
end GRHSynthesisV2.MV
