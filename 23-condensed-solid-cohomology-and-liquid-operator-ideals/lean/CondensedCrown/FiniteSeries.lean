import CondensedZenith.DirectExponent

noncomputable section
open Finset Filter Topology
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
namespace CondensedCrown.Prices

variable {ι : Type} [Fintype ι]

/-- Countable coordinate presentations, with the cost measured before squaring. -/
def series (A : ι → ι → ℝ) (b : ℝ) :=
  ∃ (x y : ℕ → ι → ℝ),
    (∀ i j, HasSum (fun k => y k i * x k j) (A i j)) ∧
    HasSum (fun k => Real.sqrt (‖x k‖ * ∑ i, |y k i|)) b

theorem finish {A : ι → ι → ℝ} {b c : ℝ} (h : series A b) (hc : b^2 < c) :
    HalfCost A c := by
  classical
  obtain ⟨x,y,he,hs⟩ := h
  let u (s : Finset ℕ) (i j : ι) := A i j - ∑ k ∈ s, y k i * x k j
  let v (i j : ι) := if i = j then (1:ℝ) else 0
  let f (s : Finset ℕ) := ∑ k ∈ s, Real.sqrt (‖x k‖ * ∑ i, |y k i|)
  have hu (i : ι) : Tendsto (fun s => u s i) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have ht := (tendsto_const_nhds (x := A i j)).sub (he i j)
    rw [sub_self] at ht
    exact ht
  have ht : Tendsto (fun s => ∑ i, Real.sqrt (‖u s i‖ * ∑ j, |v i j|)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun i _ =>
      ((hu i).norm.mul_const (∑ j, |v i j|)).sqrt)
  have hg : Tendsto f atTop (𝓝 b) := hs
  have hz := (hg.add ht).pow 2
  rw [add_zero] at hz
  obtain ⟨s,hs'⟩ := (hz.eventually (gt_mem_nhds hc)).exists
  refine ⟨↥s ⊕ ι,inferInstance,Sum.elim (fun k : s => x k) (u s),
    Sum.elim (fun k : s => y k) v,?_,?_⟩
  · intro i j
    simp [Fintype.sum_sum_type,v,ite_mul,u,← Finset.sum_attach s]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  unfold f at hs'
  rw [← Finset.sum_attach (s := s)] at hs'
  exact le_of_lt hs'

theorem pad {A : ι → ι → ℝ} {c : ℝ} (h : HalfCost A c) :
    ∃ b, series A b ∧ b^2 ≤ c := by
  classical
  obtain ⟨τ,ft,x,y,he,hc⟩ := h
  let g (t : τ) := (Fintype.equivFin τ t).val
  have hg : Function.Injective g := Fin.val_injective.comp (Fintype.equivFin τ).injective
  let X := Function.extend g x (fun _ => 0)
  let Y := Function.extend g y (fun _ => 0)
  refine ⟨_,⟨X,Y,?_,?_⟩,hc⟩
  · intro i j
    rw [he]
    apply (hg.hasSum_iff ?_).mp
    · exact (hasSum_fintype _).congr_fun fun t => by simp [X,Y,hg.extend_apply]
    intro k hk
    simp [X,Y,Function.extend_apply' _ _ _ hk]
  apply (hg.hasSum_iff ?_).mp
  · exact (hasSum_fintype _).congr_fun fun t => by simp [X,Y,hg.extend_apply]
  intro k hk
  simp [X,Y,Function.extend_apply' _ _ _ hk]

theorem same_price (A : ι → ι → ℝ) :
    sInf {a | HalfCost A a} = sInf {a | ∃ b, series A b ∧ a = b^2} := by
  classical
  obtain ⟨K,hK⟩ := (Set.finite_range (fun p : ι × ι => |A p.1 p.2|)).bddAbove
  have hh := direct_cost A (le_max_left 0 K) fun i j =>
    (hK (Set.mem_range_self (f := fun p : ι × ι => |A p.1 p.2|) (i,j))).trans (le_max_right 0 K)
  have hd : BddBelow {a | HalfCost A a} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,h⟩
    exact (sq_nonneg _).trans h
  have hd' : BddBelow {a | ∃ b, series A b ∧ a = b^2} := by
    refine ⟨0,?_⟩
    rintro _ ⟨b,_,rfl⟩
    exact sq_nonneg _
  obtain ⟨b,hb,_⟩ := pad hh
  apply le_antisymm
  · refine le_csInf ⟨_,b,hb,rfl⟩ ?_
    rintro _ ⟨d,h,rfl⟩
    apply le_of_forall_gt
    intro z hz
    obtain ⟨e,he,he'⟩ := exists_between hz
    exact (csInf_le hd (finish h he)).trans_lt he'
  apply le_csInf ⟨_,hh⟩
  intro a ha
  obtain ⟨d,he,h⟩ := pad ha
  exact (csInf_le hd' ⟨d,he,rfl⟩).trans h

end CondensedCrown.Prices
