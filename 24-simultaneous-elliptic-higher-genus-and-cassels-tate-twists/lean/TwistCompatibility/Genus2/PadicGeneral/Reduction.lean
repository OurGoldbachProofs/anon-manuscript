import TwistCompatibility.Genus2.PadicGeneral.Fields
import TwistCompatibility.Genus2.PadicGeneral.Arithmetic
import TwistCompatibility.Genus2.Family.PadicDischarge

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Reduction
open Polynomial Elliptic.Odd Local.Orbit
variable {K : Type} [Field K]

/-- The untwisted binary sextics. Index four is the integral chart for
the third model at five, obtained by scaling the affine variable. -/
def branch {R : Type} [CommRing R] (k : Fin 5) (x z : R) : R :=
  ![x*(x-z)*(x-2*z)*(x-3*z)*(x-4*z)*z,
    x*(x-5*z)*(x-z)*(x-2*z)*(x-3*z)*z,
    x*(x-25*z)*(x-5*z)*(x-30*z)*(x-z)*z,
    x*(x-5*z)*(x-z)*(x-6*z)*(x-2*z)*z,
    x*(x-5*z)*(x-z)*(x-6*z)*(5*x-z)*z] k

theorem scaled (x z : K) : branch 2 (5*x) z = (25 : K)^2 * branch 4 x z := by
  simp [branch]
  ring

theorem model_eq (k : Fin 4) (x : ℚ) :
    rationalRhs k x = 5 * branch k.castSucc x 1 := by
  fin_cases k <;> norm_num [rationalRhs,examples,Fin.prod_univ_succ,branch] <;> ring

/-- Test the finite chart and the omitted point of the reciprocal chart. -/
def Mild (f : K[X]) (a : K) : Prop :=
  f.eval a = 0 → f.derivative.eval a = 0 → (derivative (derivative f)).eval a ≠ 0

def GoodCharts (k : Fin 5) (K : Type) [Field K] : Prop :=
  (∀ x : K, Mild (branch k X 1) x) ∧ Mild (branch k 1 X) (0 : K)

/-- At a singularity of y² = f(x), the tangent cone has distinct lines
over the algebraic closure. -/
theorem distinct_lines [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {f : K[X]} {a y : K}
    (hm : Mild f a) (he : y^2 = f.eval a) (hx : f.derivative.eval a = 0)
    (hy : 2*y = 0) :
    ∃ b c : K, b ≠ c ∧ ∀ u v : K,
      v^2 - (derivative (derivative f)).eval a / 2 * u^2 = (v - b*u)*(v - c*u) := by
  rw [(mul_eq_zero.mp hy).resolve_left h2,zero_pow (by decide : 2 ≠ 0)] at he
  have hn := div_ne_zero (hm he.symm hx) h2
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq
    ((derivative (derivative f)).eval a / 2) (by decide : 0 < 2)
  refine ⟨b,-b,?_,fun u v => ?_⟩
  · intro h
    have hz : 2*b = 0 := by rw [two_mul,← sub_neg_eq_add,h.symm,sub_self]
    rw [(mul_eq_zero.mp hz).resolve_left h2,zero_pow (by decide : 2 ≠ 0)] at hb
    exact hn hb.symm
  rw [← hb]
  ring

set_option maxHeartbeats 2500000

theorem finiteZero (h2 : (2 : K) ≠ 0) (x : K) :
    Mild (branch 0 X 1) x := by
  intro he ha hb
  simp [branch,sub_eq_zero] at he
  simp [branch,derivative_mul] at ha hb
  rcases he with ((((rfl|rfl)|rfl)|rfl)|rfl)
  · apply pow_ne_zero 2 h2
    linear_combination (-4) * ha + (-1) * hb
  · apply pow_ne_zero 1 h2
    linear_combination (-2) * ha + (-1) * hb
  · apply pow_ne_zero 2 h2
    linear_combination (1) * ha + (0) * hb
  · apply pow_ne_zero 1 h2
    linear_combination (-2) * ha + (1) * hb
  · apply pow_ne_zero 2 h2
    linear_combination (-4) * ha + (1) * hb

theorem finiteOne (h2 : (2 : K) ≠ 0) (x : K) :
    Mild (branch 1 X 1) x := by
  intro he ha hb
  simp [branch,sub_eq_zero] at he
  simp [branch,derivative_mul] at ha hb
  rcases he with ((((rfl|rfl)|rfl)|rfl)|rfl)
  · apply pow_ne_zero 1 h2
    linear_combination (-4) * ha + (-1) * hb
  · apply pow_ne_zero 2 h2
    linear_combination (18) * ha + (-7) * hb
  · apply pow_ne_zero 2 h2
    linear_combination (1) * ha + (1) * hb
  · apply pow_ne_zero 1 h2
    linear_combination (0) * ha + (1) * hb
  · apply pow_ne_zero 2 h2
    linear_combination (-3) * ha + (1) * hb

theorem finiteTwo (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (x : K) :
    Mild (branch 2 X 1) x := by
  intro he ha hb
  simp [branch,sub_eq_zero] at he
  simp [branch,derivative_mul] at ha hb
  rcases he with ((((rfl|rfl)|rfl)|rfl)|rfl)
  · apply mul_ne_zero (pow_ne_zero 1 h2) (pow_ne_zero 2 h5)
    linear_combination (-28) * ha + (-11) * hb
  · apply mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 h5)
    linear_combination (-19) * ha + (-139) * hb
  · apply mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 h5)
    linear_combination (-5) * ha + (7) * hb
  · apply mul_ne_zero (pow_ne_zero 1 h2) (pow_ne_zero 2 h5)
    linear_combination (-575) * ha + (934) * hb
  · apply pow_ne_zero 3 h2
    linear_combination (-31) * ha + (23) * hb

theorem finiteThree (h2 : (2 : K) ≠ 0) (x : K) :
    Mild (branch 3 X 1) x := by
  intro he ha hb
  simp [branch,sub_eq_zero] at he
  simp [branch,derivative_mul] at ha hb
  rcases he with ((((rfl|rfl)|rfl)|rfl)|rfl)
  · apply pow_ne_zero 2 h2
    linear_combination (15) * ha + (4) * hb
  · apply pow_ne_zero 1 h2
    linear_combination (3) * ha + (7) * hb
  · apply pow_ne_zero 1 h2
    linear_combination (-1) * ha + (-1) * hb
  · apply pow_ne_zero 2 h2
    linear_combination (-42) * ha + (13) * hb
  · apply pow_ne_zero 2 h2
    linear_combination (2) * ha + (-1) * hb

theorem three_pairs (h5 : (5 : K) = 0) (x z : K) :
    branch 4 x z = -(x*(x-z)*z)^2 := by
  have hs : (6 : K) = 1 := by rw [show (6 : K) = 5+1 by ring,h5,zero_add]
  simp [branch,h5,hs]
  ring

theorem normal_at_five (h2 : (2 : K) ≠ 0) (h5 : (5 : K) = 0) :
    GoodCharts 4 K := by
  have hp : (5 : K[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) h5
  have hs : (6 : K[X]) = 1 := by rw [show (6 : K[X]) = 5+1 by ring,hp,zero_add]
  constructor
  · intro x he _ hb
    simp [branch,hp,hs,sub_eq_zero] at he
    simp [branch,hp,hs,derivative_mul] at hb
    rcases he with rfl|rfl
    · apply h2
      linear_combination -hb
    · apply h2
      linear_combination -hb
  · intro _ _ hb
    simp [branch,hp,hs,derivative_mul] at hb
    apply h2
    linear_combination -hb

theorem infinity (k : Fin 4) : Mild (branch k.castSucc 1 X) (0 : K) := by
  intro _ he
  fin_cases k <;> simp [branch,derivative_mul] at he

open scoped Classical

/-- The four rational base curves have at most ordinary double points
in both charts at every odd prime. The fifth chart is used only at five. -/
theorem odd_charts (k : Fin 4) (h2 : (2 : K) ≠ 0) :
    GoodCharts (if k = 2 ∧ (5 : K) = 0 then 4 else k.castSucc) K := by
  split
  · exact normal_at_five h2 (by tauto)
  rename_i he
  refine ⟨?_,infinity k⟩
  fin_cases k
  · exact finiteZero h2
  · exact finiteOne h2
  · exact finiteTwo h2 (fun h => he ⟨rfl,h⟩)
  · exact finiteThree h2

attribute [local instance] fivePrime

theorem two_nontrivial : cl (2 : ℚ_[5]) = (0,1) := by
  have hn : PadicInt.toZMod (2 : ℤ_[5]) ≠ 0 := by rw [map_ofNat]; decide +kernel
  have heq : ((2 : ℤ_[5]) : ℚ_[5]) = 2 := by
    simpa only [Int.cast_ofNat] using (PadicInt.coe_intCast (p := 5) (2 : ℤ))
  rw [← heq,cl_unit hn,map_ofNat]
  have he : ¬IsSquare (2 : ZMod 5) := by
    rintro ⟨a,ha⟩
    exact (by decide +kernel : ∀ z : ZMod 5, 2 ≠ z*z) a ha
  simp [bit,he]

theorem ramification_needed (k : Fin 4) :
    Endpoints (curve k) 5 2 (change k) ∧
    ¬∃ Δ, Endpoints (curve k) 1 2 Δ := by
  have hz : (2 : ℚ_[5]) ≠ 0 := by norm_num
  obtain ⟨hi,hg⟩ := checked_roots k
  refine ⟨(actual_endpoints k two_nontrivial hz).1,?_⟩
  rintro ⟨Δ,he⟩
  have hc : cl (5 : ℚ_[5]) = (1,0) := cl_prime (p := 5)
  have hd : valTransfer (curve k) 1 + 1 = change k := by
    rw [← hg,valTransfer,valTransfer,hc,cl_square one_ne_zero IsSquare.one]
    change transfer 0 _ + 1 = transfer 1 _
    rw [transfer,transfer,← show (0 : ZMod 2)+1 = 1 from zero_add 1,
      unit_shift,add_mul,J_sq]
  have ht := ((full_iff (by decide) hi one_ne_zero two_nontrivial hz Δ).mp he).1
  have h := checked_inverse k
  rw [← hd,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul,← sq,ht] at h
  rw [add_assoc,← add_assoc (valTransfer (curve k) 1),CharTwo.add_self_eq_zero,zero_add,
    CharTwo.add_self_eq_zero] at h
  exact zero_ne_one h

end TwistCompatibility.Genus2.PadicGeneral.Reduction
