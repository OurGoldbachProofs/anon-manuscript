import CondensedZenith.LowerRepair

/-! All competitive countable real representations compress to four terms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Matrix

/-- Preserve the actual upper price, including the endpoint. -/
theorem compress {s b : ℝ} (h : Rep Z s b) (hs : s ≤ capRoot) :
    ∃ x y : I → Vec, (∑ i, vecMulVec (x i) (y i)) = Z ∧
      ∑ i, root (mass (vecMulVec (x i) (y i))) ≤ s := by
  obtain ⟨u,v,p,_,_,hp,m⟩ := extract h
  obtain ⟨u₁,v₁,q,_,h₁,hq,m⟩ := extract m
  obtain ⟨u₂,v₂,r,_,h₂,hr,m⟩ := extract m
  obtain ⟨u₃,v₃,x,hx,h₃,hx',m⟩ := extract m
  let A := vecMulVec u v
  let B := vecMulVec u₁ v₁
  let C' := vecMulVec u₂ v₂
  let D := vecMulVec u₃ v₃
  let E := Z-A-B-C'-D
  let t := s-p-q-r-x
  change Rep E t x at m
  change mass A ≤ _ at hp
  change mass B ≤ _ at hq
  change mass C' ≤ _ at hr
  change mass D ≤ _ at hx'
  obtain ⟨ht,hv,hc⟩ := rep_estimate m
  have hm : mass (Z-A) ≤ q^3+r^3+x^3+mass E := by
    unfold E
    linarith only [hq,hr,hx',residual_mass (Z-A) B,residual_mass (Z-A-B) C',
      residual_mass (Z-A-B-C') D]
  have hb : t < 88/100 := by
    refine shortTail hx h₁ h₂ h₃ (by unfold t; linarith only [hs]) hv ?_
      ((oneDistance u v).trans hm) ?_
    · have he : (∑ i : I, vecMulVec (![u,u₁,u₂,(0:Vec)] i) (![v,v₁,v₂,(0:Vec)] i)) =
          Z-(Z-A-B-C') := by
        rw [Fin.sum_univ_four]
        change A+B+C'+vecMulVec (0:Vec) (0:Vec) = _
        rw [show vecMulVec (0:Vec) (0:Vec) = (0:Mat) by ext; simp]
        abel
      have ha := threeDistance _ _ rfl _ he
      unfold E
      linarith only [ha,hx',residual_mass (Z-A-B-C') D]
    linarith only [hp,hm,totalZ,residual_mass Z A]
  have he : (∑ i : I, vecMulVec (![u,u₁,u₂,u₃] i) (![v,v₁,v₂,v₃] i)) = Z-E := by
    rw [Fin.sum_univ_four]
    change A+B+C'+D = _
    unfold E
    abel
  have hsmall : mass E < 23/10 := by linarith only [hc,pow_le_pow_left₀ ht hb.le 3]
  obtain ⟨z,hz,hz'⟩ := repairCost he hsmall
  refine ⟨z,_,hz,le_of_mul_le_mul_left ?_ (root_pos
    (show 0 < retention E by unfold retention; linarith only [hsmall]))⟩
  refine hz'.trans (le_trans ?_ (restore ht hb hc hs))
  rw [Fin.sum_univ_four]
  have hq' := add_le_add (add_le_add (add_le_add (component hp) (component hq))
    (component hr)) (component hx')
  exact hq'.trans_eq (by unfold t; ring)

def lift (u : Vec) : Vec := fun i => wt i * u i
def bill (x y : Vec) := mass (vecMulVec (lift x) (lift y))

lemma freeFrame {u v : I → Vec} (h : (∑ i, vecMulVec (u i) (v i)) = Z) :
    ∃ x y : I → Vec, frame x y ∧ ∀ i, bill (x i) (y i) = mass (vecMulVec (u i) (v i)) := by
  let x (k i : I) := u k i / wt i
  let y (k i : I) := v k i / wt i
  refine ⟨x,y,?_,?_⟩
  · intro i j
    have ht := congrArg (fun A : Mat => A i j) h
    simp only [Matrix.sum_apply,vecMulVec_apply,Z,of_apply] at ht
    simp only [x,y,div_mul_div_comm,← Finset.sum_div,ht]
    have := wtPos i
    have := wtPos j
    field_simp
  intro i
  have hs (u : Vec) : lift (fun j => u j / wt j) = u := by
    funext j
    exact mul_div_cancel₀ _ (wtPos _).ne'
  unfold bill x y
  rw [hs,hs]

lemma minBill {x y : I → Vec} (h : frame x y) (k : I) :
    23/10 ≤ bill (x k) (y k) := by
  have he : mass (vecMulVec (x k) (y k)) * ((76428/87691)^2)^2 ≤ bill (x k) (y k) := by
    have hl (i : I) : (76428/87691)^2 ≤ wt i := by fin_cases i <;> norm_num [wt,rad]
    unfold bill mass
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [vecMulVec_apply,lift,abs_mul,abs_of_pos (wtPos _)]
    rw [mul_mul_mul_comm (wt i),sq ((76428/87691:ℝ)^2),mul_comm (wt i*wt j)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hl i) (hl j) (sq_nonneg _) (wtPos i).le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [mass_rank] at he
  linarith only [he,trace_bound (trace_four h k)]

lemma problem {s b : ℝ} (h : Rep Z s b) (hs : s ≤ capRoot) :
    ∃ x y : I → Vec, frame x y ∧
      Antitone (fun i => bill (x i) (y i)) ∧
      (∀ i, 23/10 ≤ bill (x i) (y i)) ∧
      (∑ i, root (bill (x i) (y i))) ≤ s := by
  obtain ⟨u,v,hu,hv⟩ := compress h hs
  obtain ⟨x,y,hxy,he⟩ := freeFrame hu
  let e := Tuple.sort (fun i => -bill (x i) (y i))
  refine ⟨x ∘ e,y ∘ e,?_,?_,fun i => minBill hxy (e i),?_⟩
  · intro i j
    exact (Equiv.sum_comp e (fun l => x l i * y l j)).trans (hxy i j)
  · intro i j hij
    exact neg_le_neg_iff.mp
      (Tuple.monotone_sort (fun l => -bill (x l) (y l)) hij)
  exact (Equiv.sum_comp e (fun i => root (bill (x i) (y i)))).trans_le
    (by simp only [he]; exact hv)

end CondensedZenith.Anisotropic
