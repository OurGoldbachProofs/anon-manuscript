import CondensedFrontier.PriceVote

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u x : I → ℝ} {s : Finset I} {b : Bool}

lemma Ready.mix {y z : I → ℝ} {a c : ℝ}
    (hx : Ready u s b x) (hy : Ready u s b y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a+c=1)
    (hz : ∀ i ∈ s, z i = a*x i+c*y i) : Ready u s b z := by
  obtain ⟨d,hd,hd'⟩ := hx
  obtain ⟨f,hf,hf'⟩ := hy
  refine ⟨fun e => a*d e+c*f e,?_,?_⟩
  · have hh := add_le_add (mul_le_mul_of_nonneg_left hd ha) (mul_le_mul_of_nonneg_left hf hc)
    rw [← add_mul,he,one_mul,mul_sum,mul_sum,← sum_add_distrib] at hh
    exact le_trans (sum_le_sum fun i _ => blend_abs ha hc) hh
  have hh := add_le_add (mul_le_mul_of_nonneg_left hd' ha) (mul_le_mul_of_nonneg_left hf' hc)
  rw [← add_mul,he,one_mul,mul_sum,mul_sum,← sum_add_distrib] at hh
  refine le_trans ?_ hh
  refine sum_le_sum fun e _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [hz i hi,show a*x i+c*y i-(a*d e+c*f e)*(spin e i*u i) =
    a*(x i-d e*(spin e i*u i))+c*(y i-f e*(spin e i*u i)) by ring]
  exact blend_abs ha hc

lemma ready_box (b : Bool) (hs : s.card = 7) (hu : ∀ i, 0 ≤ u i)
    (hx : ∀ i ∈ s, |x i| ≤ u i) : Ready u s b x := by
  let S : Set (↥s → ℝ) := {y | ∀ z : I → ℝ, (∀ i : ↥s, z i = y i) → Ready u s b z}
  have hc : Convex ℝ S := by
    intro y hy w hw a c ha hc he z hz
    let y' := fun i => if h : i ∈ s then y ⟨i,h⟩ else 0
    let w' := fun i => if h : i ∈ s then w ⟨i,h⟩ else 0
    refine (hy y' (by simp [y'])).mix (hw w' (by simp [w'])) ha hc he ?_
    intro i hi
    simpa [y',w',hi] using hz ⟨i,hi⟩
  let t := fun i : ↥s => ({-u i,u i} : Set ℝ)
  have ht : Set.univ.pi t ⊆ S := by
    intro y hy z hz
    refine ready_vertex b hs fun i hi => ?_
    have h' : y ⟨i,hi⟩ = -u i ∨ y ⟨i,hi⟩ = u i := hy _ (Set.mem_univ _)
    have he : z i = y ⟨i,hi⟩ := hz ⟨i,hi⟩
    rw [he]
    rcases h' with h|h <;> simp [h,abs_of_nonneg (hu i)]
  have hm : (fun i : ↥s => x i) ∈ convexHull ℝ (Set.univ.pi t) := by
    apply mem_convexHull_pi
    intro i _
    change x i ∈ convexHull ℝ ({-u i,u i} : Set ℝ)
    rw [convexHull_pair,segment_eq_Icc (by linarith only [hu i])]
    exact abs_le.mp (hx i i.2)
  exact (convexHull_min ht hc hm) x (fun _ => rfl)

end CondensedFrontier.Price
