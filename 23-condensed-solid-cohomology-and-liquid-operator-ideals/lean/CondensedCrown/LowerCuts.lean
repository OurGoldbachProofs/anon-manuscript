import CondensedCrown.LowerFacets

noncomputable section
open Finset Matrix CondensedZenith.Anisotropic CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
namespace CondensedCrown.Tuned

/-- Integer numerator of each new square-root weight. -/
def numer : I → ℕ := ![1689901259043,871563936098,10^12,10^12]
def radius (i : I) : ℝ := (numer i:ℝ)/10^12
def weight (i : I) : ℝ := radius i ^ 2
def count (a : Code) : ℤ := ∑ i, (numer i:ℤ)^2 * |digit a i|
def tests (m : Masks) (a : Form) := ∀ k, ∀ u ∈ m k false, ∀ v ∈ m k true,
    ¬ breaks (m k false) u → ¬ breaks (m k true) v →
    |amplitude a k u v| * 10^48 ≤ a.coeff k * (count u * count v)

lemma dominates (i : I) : wt i ≤ weight i := by
  fin_cases i <;> norm_num [wt,rad,weight,radius,numer]

lemma decodeCount (a : Code) :
    (∑ i, weight i * |decode a i|) * 10^24 = (count a : ℝ) := by
  rw [Finset.sum_mul,count]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  unfold weight radius decode
  ring

lemma newCost (a b : Code) :
    sizeAt weight (decode a) (decode b) * 10^48 = ((count a * count b:ℤ):ℝ) := by
  rw [sizeAt,Int.cast_mul,← decodeCount,← decodeCount]
  ring

lemma applyCut {x y : I → Vec} (hf : frame x y) {R : Region} {m : Masks}
    (hc : covers R x y) (hr : restrictedCodes R) (hm : follows R m)
    {a : Form} (h : tests m a) :
    (cut (translated a)).rhs ≤ pairing (cut (translated a)).coeff
       (fun i => sizeAt weight (x i) (y i)) := by
  rw [← testFrame _ hf]
  refine sum_le_sum fun k _ => rectangle (hc k false) (hc k true) ?_
  intro u v hu hv
  obtain ⟨b,rfl⟩ := atomCode hr hu
  obtain ⟨c,rfl⟩ := atomCode hr hv
  obtain ⟨hb,hb'⟩ := maskSpec hm hu
  obtain ⟨hd,hd'⟩ := maskSpec hm hv
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 10^48)
  rw [← amplitudeEq,mul_assoc,newCost]
  change _ ≤ (a.coeff k:ℝ) * _
  exact_mod_cast h k b hb c hd hb' hd'

/-- The initial total constraint is also a cut. -/
def initialForm : Form where
  table i j := (numer i:ℤ)^2 * (numer j:ℤ)^2
  coeff _ := 10^48
  offset _ := 0

theorem total (m : Masks) : tests m initialForm := by
  intro k u _ v _ _ _
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [count,count,Finset.sum_mul,amplitude]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  have hx : |signMatrix i j| = 1 := by unfold signMatrix; split <;> norm_num
  simp only [initialForm,add_zero,abs_mul,hx,mul_one,abs_of_nonneg (sq_nonneg (numer i:ℤ)),abs_of_nonneg (sq_nonneg (numer j:ℤ))]
  exact le_of_eq (by ring)

end CondensedCrown.Tuned
