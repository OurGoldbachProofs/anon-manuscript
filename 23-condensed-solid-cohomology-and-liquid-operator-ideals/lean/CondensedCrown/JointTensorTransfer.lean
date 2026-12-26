import CondensedCrown.JointTensorCost

/-! Product prices normalized by the size of each factor, valid for arbitrary labels. -/

noncomputable section
open Module Finset CondensedDeep
open CondensedAnalytic.OperatorIdeals.C3 CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Joint

lemma price_cancel {d e f : ℝ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (n r u : ℝ) :
    n / (d * (e*f)) * (tensorConstant * d^recursiveExponent * ((e*r) * (f*u))) =
      n * (tensorConstant * d^(recursiveExponent-1) * r * u) := by
  rw [Real.rpow_sub_one hd.ne']
  field_simp

theorem transfer {D E F ι : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    [Fintype D] [Fintype E] [Fintype F] [Fintype ι] [DecidableEq D]
    (t : ι → D) (g : ι → E) (h : ι → F) (M : E → ℝ) (N : F → ℝ)
    {r u : ℝ} (hr : HalfCost (fun i j => M (i-j)) ((Fintype.card E:ℝ)*r))
    (hu : HalfCost (fun i j => N (i-j)) ((Fintype.card F:ℝ)*u)) :
    HalfCost (fun i j => eye (t i) (t j) * M (g i-g j) * N (h i-h j))
      ((Fintype.card ι:ℝ) * (tensorConstant * (Fintype.card D:ℝ)^(recursiveExponent-1) * r * u)) := by
  let k (i : ι) := (t i,g i,h i)
  let P (x : D × E × F) := (if x.1 = 0 then (1:ℝ) else 0) * (M x.2.1 * N x.2.2)
  have e (x y : D × E × F) :
      P (x-y) = eye x.1 y.1 * (M (x.2.1-y.2.1) * N (x.2.2-y.2.2)) := by
    simp only [P,Prod.fst_sub,Prod.snd_sub,sub_eq_zero,eye]
  have hc : HalfCost (fun x y => P (x-y)) (tensorConstant * (Fintype.card D:ℝ)^recursiveExponent *
      (((Fintype.card E:ℝ)*r) * ((Fintype.card F:ℝ)*u))) := by
    simp_rw [e]
    exact tensor_cost (identity_cost D) (tensor_cost hr hu)
  have hcost := Pullback.translate k P hc
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    price_cancel (by positivity) (by positivity) (by positivity)] at hcost
  simpa only [e,k,mul_assoc] using hcost

end CondensedCrown.Joint
