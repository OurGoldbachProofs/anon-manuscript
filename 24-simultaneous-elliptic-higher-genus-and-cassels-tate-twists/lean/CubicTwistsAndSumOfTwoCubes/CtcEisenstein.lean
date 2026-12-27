module
public import CubicTwistsAndSumOfTwoCubes.CtcInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open NumberField IsCyclotomicExtension.Rat.Three

section
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation "ω" => hζ.toInteger
local notation "π₃" => (hζ.toInteger - 1)
include hζ

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma omega_rel : ω^2 = -ω - 1 := eta_sq hζ

lemma coordinates (w : 𝓞 K) : ∃ a b : ℤ, w = (a : 𝓞 K) + b*ω := by
  have hw : w ∈ Algebra.adjoin ℤ ({ω} : Set (𝓞 K)) := by
    rw [← hζ.integralPowerBasis_gen,hζ.integralPowerBasis.adjoin_gen_eq_top]
    exact Algebra.mem_top
  induction hw using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨0,1,by simp⟩
  | algebraMap z => exact ⟨z,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
    push_cast
    linear_combination (b:𝓞 K)*d * omega_rel hζ

omit [IsCyclotomicExtension {3} ℚ K] in
lemma coordinate_unique {a b c d : ℤ}
    (e : (a:𝓞 K)+b*ω = (c:𝓞 K)+d*ω) : a=c ∧ b=d := by
  have eq : (a-c)^2-(a-c)*(b-d)+(b-d)^2 = 0 := by
    apply (Int.cast_injective (α := 𝓞 K))
    push_cast
    linear_combination ((a:𝓞 K)-c-(b-d)*(1+ω))*e + ((b:𝓞 K)-d)^2 * omega_rel hζ
  have h : (a-c)^2+(b-d)^2 ≤ 0 := by nlinarith [sq_nonneg (a-c-(b-d))]
  constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg (b-d)]

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma pi_sq_three : π₃^2 ∣ 3 := by
  refine ⟨-ω^2,?_⟩
  linear_combination (ω^2-3*ω+3) * omega_rel hζ

lemma eisenstein_unit {w : 𝓞 K} {A : ℤ} (u : (𝓞 K)ˣ)
    (hw : ¬ π₃ ∣ w) (ha : (3 : 𝓞 K) ∣ w^3*u - A) : u = 1 ∨ u = -1 := by
  apply eq_one_or_neg_one_of_unit_of_congruent hζ
  have hd := (pi_sq_three hζ).trans ha
  have he : π₃^2 ∣ π₃^4 := pow_dvd_pow _ (by decide)
  rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ hw with h|h
  · refine ⟨A,?_⟩
    convert dvd_sub hd (dvd_mul_of_dvd_left (he.trans h) (u:𝓞 K)) using 1
    ring
  · refine ⟨-A,?_⟩
    convert dvd_sub (dvd_mul_of_dvd_left (he.trans h) (u:𝓞 K)) hd using 1
    push_cast
    ring

lemma eisenstein_split {A B : ℤ} (hc : IsCoprime A B) (hb : 3 ∣ B)
    (h3 : IsCoprime (A^2-A*B+B^2) 3)
    (h : ∃ m c : ℤ, IsCoprime (A^2-A*B+B^2) m ∧ (A^2-A*B+B^2)*m=c^3) :
    ∃ a b : ℤ, A=a^3-3*a*b^2+b^3 ∧ B=3*a*b*(a-b) := by
  let : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let U := (A:𝓞 K)+B*ω
  let V := (A:𝓞 K)-B-B*ω
  have norm : U*V = ((A^2-A*B+B^2 : ℤ):𝓞 K) := by
    unfold U V
    push_cast
    linear_combination -(B:𝓞 K)^2 * omega_rel hζ
  have hu : IsCoprime U 3 := by
    have h₁ : IsCoprime (U*V) 3 := by
      rw [norm]; exact_mod_cast (h3.intCast (R := 𝓞 K))
    exact h₁.of_mul_left_left
  have hub : IsCoprime U (B:𝓞 K) := by
    unfold U
    rw [add_comm]
    exact (hc.intCast (R := 𝓞 K)).mul_add_left_left _
  have huv : IsCoprime U V := by
    have h₁ : IsCoprime U ((U-V)*(U-V)) := by
      rw [show (U-V)*(U-V) = -(3:𝓞 K)*B^2 by
        unfold U V
        linear_combination 4*(B:𝓞 K)^2 * omega_rel hζ]
      exact hu.neg_right.mul_right hub.pow_right
    simpa using h₁.of_mul_right_left.neg_right.mul_add_left_right 1
  obtain ⟨m,c,hc',he⟩ := h
  have hm : IsCoprime U (m:𝓞 K) := by
    have hm' : IsCoprime (U*V) (m:𝓞 K) := by rw [norm]; exact hc'.intCast
    exact hm'.of_mul_left_left
  have e : U*(V*m) = (c:𝓞 K)^3 := by rw [← mul_assoc,norm]; exact_mod_cast he
  obtain ⟨w,u,hw⟩ := exists_associated_pow_of_associated_pow_mul (huv.mul_right hm)
    (show Associated ((c:𝓞 K)^3) (U*(V*m)) by rw [e])
  have nd : ¬π₃ ∣ w := fun hd => hζ.zeta_sub_one_prime'.not_isUnit
    (hu.isUnit_of_dvd' (hw ▸ dvd_mul_of_dvd_left (dvd_pow hd (by decide : 3 ≠ 0)) (u:𝓞 K))
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (pi_sq_three hζ)))
  have ha : (3 : 𝓞 K) ∣ w^3*u - A := by
    rw [hw, show U - A = B*ω by unfold U; ring]
    apply dvd_mul_of_dvd_left
    obtain ⟨k,hk⟩ := hb
    exact ⟨k,by rw [hk];push_cast;rfl⟩
  have hcub : ∃ z : 𝓞 K, U = z^3 := by
    rcases eisenstein_unit hζ u nd ha with rfl|rfl
    · exact ⟨w,by simpa using hw.symm⟩
    · exact ⟨-w,by rw [← hw]; simp; ring⟩
  obtain ⟨z,hz⟩ := hcub
  obtain ⟨a,b,rfl⟩ := coordinates hζ z
  refine ⟨a,b,coordinate_unique hζ ?_⟩
  change U = _
  rw [hz]
  push_cast
  linear_combination ((b:𝓞 K)^3*(ω-1)+3*a*b^2) * omega_rel hζ

end

end CubicTwistsAndSumOfTwoCubes
