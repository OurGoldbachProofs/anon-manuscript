import TwistCompatibility.Genus2.PadicGeneral.GraphTest

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix hiding J
open Local.Orbit (Congruent form nilReps tally)

namespace Sextic
variable {K : Type} [Field K]

def finite (a : Fin 5 → K) (b : K) (i : Fin 5) := (a i-b)⁻¹
def lead (a : Fin 5 → K) (b l : K) := l * ∏ i, (b-a i)
def sextic (a : Fin 5 → K) (b l X : K) := l * (X-b) * ∏ i, (X-a i)
def quintic (a : Fin 5 → K) (b l X : K) := lead a b l * ∏ i, (X-finite a b i)

theorem advance {a : Fin 5 → K} {b X : K} (hb : ∀ i, a i ≠ b) (hx : X ≠ b) (i : Fin 5) :
    (X-b)⁻¹ - finite a b i = (X-a i) / ((X-b)*(b-a i)) := by
  unfold finite
  have hd := sub_ne_zero.mpr hx
  have he := sub_ne_zero.mpr (hb i)
  rw [← neg_sub (a i) b]
  field_simp
  ring

theorem change_square {a : Fin 5 → K} {b X Y l : K} (hb : ∀ i, a i ≠ b) (hx : X ≠ b) :
    Y^2 = sextic a b l X ↔ (Y/(X-b)^3)^2 = quintic a b l (X-b)⁻¹ := by
  have he := sub_ne_zero.mpr hx
  have hn : ∏ i, (b-a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hb i).symm
  unfold quintic sextic lead
  simp_rw [advance hb hx]
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,div_pow]
  field_simp

theorem center_value {a : Fin 5 → K} {b : K} (hb : ∀ i, a i ≠ b) (l : K) :
    quintic a b l 0 = l := by
  have he (i : Fin 5) : (b-a i) * (0-finite a b i) = 1 := by
    simp only [finite,zero_sub,← inv_neg,neg_sub]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hb i).symm)
  simp only [quintic,lead,mul_assoc,← Finset.prod_mul_distrib,he,Finset.prod_const_one,mul_one]

theorem injective {a : Fin 5 → K} (ha : Function.Injective a) (b : K) :
    Function.Injective (finite a b) := fun _ _ he => ha (sub_left_inj.mp (inv_injective he))

theorem leading_ne {a : Fin 5 → K} {b l : K} (hb : ∀ i, a i ≠ b) (hl : l ≠ 0) :
    lead a b l ≠ 0 :=
  mul_ne_zero hl (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hb i).symm)

variable {b : ℚ_[p]}

theorem six_rows (hb : ∀ i, r i ≠ b) (hx : x ≠ b) :
    y^2 = sextic r b d x ∧
      (∑ i, z i) = 0 ∧ (∀ i, x ≠ r i → z i = cl (lead r b d) +
        cl ((x-r i) / ((x-b)*(b-r i)))) ↔
    (y/(x-b)^3)^2 = rhs (finite r b) (lead r b d) (x-b)⁻¹ ∧
      Factors (finite r b) (lead r b d) (x-b)⁻¹ z := by
  rw [change_square hb hx,Factors]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  apply forall_congr'
  intro i
  have h : (x-b)⁻¹ ≠ finite r b i ↔ x ≠ r i := by simp [finite]
  rw [h,advance hb hx]

theorem cl_inv {a : ℚ_[p]} (ha : a ≠ 0) : cl a⁻¹ = cl a := by
  apply CharTwo.add_eq_zero.mp
  rw [← cl_mul (inv_ne_zero ha) ha,inv_mul_cancel₀ ha]
  exact cl_square one_ne_zero IsSquare.one

theorem parity_lead (hb : ∀ i, r i ≠ b) (hd : d ≠ 0) :
    (cl (lead r b d)).1 = (cl d).1 + ∑ i, (cl (b-r i)).1 := by
  have hn : ∏ i, (b-r i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hb i).symm
  rw [lead,cl_mul hd hn,cl_product _ _ hn,Prod.fst_add,Prod.fst_sum]

theorem parity_gap (hr : Function.Injective r) (hb : ∀ i, r i ≠ b) (i j : Fin 5) :
    depths (finite r b) i j =
      depths r i j + (cl (b-r i)).1 + (cl (b-r j)).1 := by
  by_cases ht : i = j
  · subst j
    simp [depths,add_assoc,CharTwo.add_self_eq_zero]
  have hi := sub_ne_zero.mpr (hb i)
  have hj := sub_ne_zero.mpr (hb j).symm
  unfold depths
  rw [show finite r b i = (r i-b)⁻¹ from rfl, advance hb (hb i),div_eq_mul_inv,
    cl_mul (sub_ne_zero.mpr (hr.ne ht)) (inv_ne_zero (mul_ne_zero hi hj)),
    cl_inv (mul_ne_zero hi hj),cl_mul hi hj,Prod.fst_add,Prod.fst_add,
    parity_same (norm_sub_rev (r i) b),add_assoc]

end Sextic

end TwistCompatibility.Genus2.PadicGeneral
