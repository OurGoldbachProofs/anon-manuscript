import CondensedAnalytic.LiquidTheory.StripFinite

/-! A single coloring simultaneously controls the costs on all
finite rectangles. Compactness is used only on the binary cube. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Price
variable {a b x y z t P Q L : ℝ}
variable {I J : Type} {s t : Finset I} {l : Finset J} {u : I → ℝ} {v : J → ℝ}
open CondensedAnalytic.LiquidTheory.Spectrum

lemma part_nn (hv : ∀ i, 0 ≤ v i) (l : Finset J) (g : J → Bool) : 0 ≤ part v l g :=
  sum_nonneg fun i _ => by split <;> simp [hv i]

lemma part_le (hv : ∀ i, 0 ≤ v i) {l' : Finset J} (hl : l ⊆ l') (g : J → Bool) :
    part v l g ≤ part v l' g :=
  sum_le_sum_of_subset_of_nonneg hl (fun i _ _ => by split <;> simp [hv i])

lemma horizontal_le (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {l' : Finset J} (hs : s ⊆ t) (hl : l ⊆ l') (P : I → J → Bool) :
    horizontal u v s l P ≤ horizontal u v t l' P := by
  exact (sum_le_sum (s := s) (fun i _ => mul_le_mul_of_nonneg_left
    (root_mono (part_nn hv l (P i)) (part_le hv hl (P i))) (root_nn (hu i)))).trans
      (sum_le_sum_of_subset_of_nonneg hs fun i _ _ =>
        mul_nonneg (root_nn (hu _)) (root_nn (part_nn hv _ _)))

lemma price_le (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {l' : Finset J} (hs : s ⊆ t) (hl : l ⊆ l') (P : I → J → Bool) :
    price u v s l P ≤ price u v t l' P :=
  add_le_add (horizontal_le hu hv hs hl _) (horizontal_le hv hu hl hs _)

lemma root_cont : Continuous root := Real.continuous_rpow_const (by norm_num)

lemma horiz_cont (u : I → ℝ) (v : J → ℝ) (s : Finset I) (l : Finset J) :
    Continuous (horizontal u v s l) := by
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (root_cont.comp ?_)
  refine continuous_finsetSum _ fun j _ => ?_
  let f (b : Bool) : ℝ := if b then v j else 0
  exact (continuous_of_discreteTopology (f := f)).comp
    ((continuous_apply j).comp (continuous_apply i))

lemma price_cont (u : I → ℝ) (v : J → ℝ) (s : Finset I) (l : Finset J) :
    Continuous (price u v s l) := by
  have hs : Continuous (swap (I := I) (J := J)) := continuous_pi fun j => continuous_pi fun i =>
    (continuous_of_discreteTopology (f := Bool.not)).comp
      ((continuous_apply j).comp (continuous_apply i))
  exact (horiz_cont u v s l).add ((horiz_cont v u l s).comp hs)

def capacity (u : I → ℝ) := potential (∑' i, Real.sqrt (u i))

lemma credit_le (h : Moment u (1/2)) (s : Finset I) : credit u s ≤ capacity u := by
  have hh : Summable (fun i => Real.sqrt (u i)) := by simpa only [Real.sqrt_eq_rpow,Moment] using h
  exact potential_mono (total_nn _ _) (hh.sum_le_tsum s (fun _ _ => Real.sqrt_nonneg _))

theorem uniform (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hx : Moment u (1/2)) (hy : Moment v (1/2)) :
    ∃ P, ∀ (s : Finset I) (l : Finset J),
      price u v s l P ≤ K * capacity u * capacity v := by
  let C := K * capacity u * capacity v
  let A (z : Finset I × Finset J) := {P | price u v z.1 z.2 P ≤ C}
  have ha (z) : IsClosed (A z) := isClosed_le (price_cont ..) continuous_const
  have hf (s : Finset (Finset I × Finset J)) :
      (Set.univ ∩ ⋂ z ∈ s, A z).Nonempty := by
    obtain ⟨P,h⟩ := finite_price hu hv (s.biUnion Prod.fst) (s.biUnion Prod.snd)
    refine ⟨P,Set.mem_univ _,Set.mem_iInter₂.mpr fun z hz => ?_⟩
    have hk : 0 ≤ K := root_nn (by norm_num)
    exact ((price_le hu hv (subset_biUnion_of_mem Prod.fst hz)
      (subset_biUnion_of_mem Prod.snd hz) P).trans h).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (credit_le hx _) hk)
          (credit_le hy _) (credit_nn ..) (mul_nonneg hk (potential_nn _)))
  obtain ⟨P,_,h⟩ := isCompact_univ.inter_iInter_nonempty A ha hf
  exact ⟨P,fun s l => Set.mem_iInter.mp h (s,l)⟩

end CondensedAnalytic.LiquidTheory.Price
