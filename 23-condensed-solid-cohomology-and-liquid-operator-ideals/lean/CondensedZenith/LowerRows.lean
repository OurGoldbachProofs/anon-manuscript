import CondensedZenith.LowerScale
import CondensedZenith.LowerPoly

/-! A common integer denominator encodes every projected row injectively. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

structure Row where
  coeff : I → ℤ
  rhs : ℤ

def scale : ℤ := 10*87691^4
def Row.plane (p : Row) : Plane :=
  ⟨fun i => (p.coeff i:ℝ)/scale,(p.rhs:ℝ)/scale⟩
def Row.value (p : Row) (r : Ray) :=
  (∑ i, p.coeff i * (r.tail i : ℤ)) - p.rhs * (r.top 0:ℤ)

def cutRow (a : Form) : Row :=
  ⟨fun i => ![a.coeff 1,a.coeff 2,a.coeff 3,-rightSide a] i * scale,-a.coeff 0 * scale⟩
def massRow : Row :=
  ⟨![scale,scale,scale,-(∑ i, weightNumerator i)^2 * 10],-scale⟩
def basicRows : Finset Row :=
  {⟨![-scale,0,0,0],-scale⟩,⟨![scale,-scale,0,0],0⟩,⟨![0,scale,-scale,0],0⟩,
    ⟨![0,0,scale,-23*87691^4],0⟩,⟨![0,0,0,scale],0⟩}

lemma scalePos : 0 < (scale:ℝ) := by norm_num [scale]

lemma planeExt {p q : Plane} (h : ∀ i, p.coeff i = q.coeff i) (e : p.rhs = q.rhs) :
    p = q := by
  have he := funext h
  cases p; cases q
  congr

lemma rowInj : Function.Injective Row.plane := by
  intro p q he
  have eq : p.coeff = q.coeff := by
    funext i
    have hi := congrArg (fun f : Plane => f.coeff i) he
    change (p.coeff i:ℝ) / scale = (q.coeff i:ℝ) / scale at hi
    exact_mod_cast (div_left_inj₀ scalePos.ne').mp hi
  have hh := congrArg Plane.rhs he
  change (p.rhs:ℝ) / scale = (q.rhs:ℝ) / scale at hh
  have hr : p.rhs = q.rhs := by exact_mod_cast (div_left_inj₀ scalePos.ne').mp hh
  cases p; cases q
  congr

lemma cutRowSpec (a : Form) : (cutRow a).plane = projectPlane (cut (translated a)) := by
  apply planeExt
  · intro i
    unfold projectPlane
    rw [rhsEq]
    fin_cases i <;> simp [cutRow,Row.plane,cut,translated,scalePos.ne']
  simp [cutRow,Row.plane,projectPlane,cut,translated,scalePos.ne',neg_div]

lemma massRowSpec : massRow.plane = totalPlane := by
  apply planeExt
  · intro i
    fin_cases i <;> norm_num [massRow,Row.plane,scale,totalPlane,projectPlane,
      weightNumerator,Fin.sum_univ_four,mass,Z,H,wt,rad]
  norm_num [massRow,Row.plane,scale,totalPlane,projectPlane]

lemma basicSpec : basicRows.image Row.plane = simplex := by
  simp only [basicRows,image_insert,image_singleton,simplex]
  congr 1
  · apply planeExt <;> (try intro i; fin_cases i) <;> norm_num [Row.plane,scale]
  congr 1
  · apply planeExt <;> (try intro i; fin_cases i) <;> norm_num [Row.plane,scale]
  congr 1
  · apply planeExt <;> (try intro i; fin_cases i) <;> norm_num [Row.plane,scale]
  congr 1
  · apply planeExt <;> (try intro i; fin_cases i) <;> norm_num [Row.plane,scale]
  congr 1
  apply planeExt <;> (try intro i; fin_cases i) <;> norm_num [Row.plane,scale,horizon]

theorem rowValue (p : Row) {r : Ray} (hr : 0 < r.top 0) :
    (p.value r : ℝ) = slack p.plane r.norm * r.top 0 * scale := by
  unfold Row.value
  push_cast
  simp only [slack,pairing,Row.plane,sub_mul,Finset.sum_mul,mul_assoc,clearScale hr]
  congr 1
  · exact sum_congr rfl fun i _ => by have := scalePos; field_simp
  have := scalePos
  field_simp

lemma rowPositive (p : Row) {r : Ray} (hr : 0 < r.top 0) :
    0 < p.value r ↔ 0 < slack p.plane r.norm := by
  have hp : (0:ℝ) < r.top 0 := by exact_mod_cast hr
  rw [← Int.cast_pos (R := ℝ),rowValue _ hr,mul_pos_iff_of_pos_right scalePos,
    mul_pos_iff_of_pos_right hp]

lemma rowNegative (p : Row) {r : Ray} (hr : 0 < r.top 0) :
    p.value r < 0 ↔ slack p.plane r.norm < 0 := by
  have hp : (0:ℝ) < r.top 0 := by exact_mod_cast hr
  rw [← Int.cast_lt_zero (R := ℝ),rowValue _ hr,← neg_pos,← neg_mul,← neg_mul,
    mul_pos_iff_of_pos_right scalePos,mul_pos_iff_of_pos_right hp,neg_pos]

lemma rowNonnegative (p : Row) {r : Ray} (hr : 0 < r.top 0) :
    0 ≤ p.value r ↔ 0 ≤ slack p.plane r.norm := by
  rw [← not_lt,← not_lt,rowNegative p hr]

lemma rowZero (p : Row) {r : Ray} (hr : 0 < r.top 0) :
    p.value r = 0 ↔ slack p.plane r.norm = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff]
  simp only [← not_lt,rowNegative p hr,rowPositive p hr]

end CondensedZenith.Anisotropic
