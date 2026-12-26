import TwistCompatibility.Genus2.Local.Topology

noncomputable section
namespace TwistCompatibility.Genus2.Local.Topology
open Finset Metric
variable {X : Type*} [MetricSpace X] (a : Fin 6 → X)

/-- The closed ball with minimal radius containing two given leaves. -/
def branchBall (i j : Fin 6) : Side :=
  univ.filter fun k => dist (a k) (a i) ≤ dist (a j) (a i)

theorem at_branch (i j k : Fin 6) :
    k ∈ branchBall a i j ↔ a k ∈ closedBall (a i) (dist (a j) (a i)) := by
  simp [branchBall, mem_closedBall]

theorem singleton_ball (ha : Function.Injective a) (i : Fin 6) :
    branchBall a i i = {i} := by
  ext k
  simp [branchBall, dist_le_zero, ha.eq_iff]

/-- Only internal splits survive in the reduced unrooted tree. -/
def properBalls : Cuts :=
  univ.filter fun s : Side => 2 ≤ s.card ∧ 2 ≤ sᶜ.card ∧ ∃ i j, s = branchBall a i j

def clusterCuts : Cuts := (properBalls a).image orient

theorem proper_iff (s : Side) : s ∈ properBalls a ↔
    2 ≤ s.card ∧ 2 ≤ sᶜ.card ∧ ∃ i j, s = branchBall a i j := by
  simp [properBalls]

variable [IsUltrametricDist X]

/-- Arbitrary centers and radii give the very same finite family. -/
theorem all_balls (s : Side) : s ∈ properBalls a ↔
    2 ≤ s.card ∧ 2 ≤ sᶜ.card ∧ ∃ x r, ∀ k, k ∈ s ↔ a k ∈ closedBall x r := by
  rw [proper_iff]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,_,at_branch a i j⟩
  rintro ⟨x,r,hr⟩
  have hs : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := id hs
  have hc := IsUltrametricDist.closedBall_eq_of_mem ((hr i).mp hi)
  simp only [hc,mem_closedBall] at hr
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun k => dist (a k) (a i)) hs
  refine ⟨i,j,?_⟩
  ext k
  rw [at_branch,mem_closedBall]
  exact ⟨hmax k,fun hk => (hr k).mpr (hk.trans ((hr j).mp hj))⟩

theorem laminar {s t : Side} (hs : s ∈ properBalls a) (ht : t ∈ properBalls a) :
    s ⊆ t ∨ t ⊆ s ∨ Disjoint s t := by
  obtain ⟨x,r,hx⟩ := ((all_balls a s).mp hs).2.2
  obtain ⟨y,u,hy⟩ := ((all_balls a t).mp ht).2.2
  rcases IsUltrametricDist.closedBall_subset_trichotomy x y r u with h|h|h
  · exact .inl fun i hi => (hy i).mpr (h ((hx i).mp hi))
  · exact .inr (.inl fun i hi => (hx i).mpr (h ((hy i).mp hi)))
  exact .inr (.inr (disjoint_left.mpr fun i hi hi' =>
    Set.disjoint_left.mp h ((hx i).mp hi) ((hy i).mp hi')))

theorem flip_left {s t : Side} (h : compatible s t) : compatible sᶜ t := by
  rcases h with h|h|h|h
  · exact .inr (.inr (.inr (by simpa using h)))
  · exact .inr (.inr (.inl (disjoint_left.mpr fun _ ha hb => mem_compl.mp ha (h hb))))
  · exact .inr (.inl fun _ ht => mem_compl.mpr fun hs => disjoint_left.mp h hs ht)
  · exact .inl h

theorem swap_cuts {s t : Side} (h : compatible s t) : compatible t s := by
  rcases h with h|h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inr (.inr (by simpa using compl_subset_compl.mpr h)))

theorem oriented {s t : Side} (h : compatible s t) : compatible (orient s) (orient t) := by
  have h' := swap_cuts (flip_left (swap_cuts h))
  unfold orient
  split <;> split
  · exact h
  · exact h'
  · exact flip_left h
  · exact flip_left h'

theorem cluster_tree : Tree (clusterCuts a) := by
  constructor
  · intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    obtain ⟨h,k,_⟩ := (proper_iff a s).mp hs
    exact (orientation s h k).1
  intro v hv w hw
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
  exact oriented ((laminar a hs ht).imp_right (Or.imp_right Or.inl))

theorem classify_clusters :
    let T := clusterCuts a
    ((∀ x ∈ T, x.card = 2) ∧ T.card ≤ 3) ∨
    ∃ A ∈ T, A.card = 3 ∧ (twigs T A).card ≤ 1 ∧ (twigs T Aᶜ).card ≤ 1 ∧
      T = insert A (twigs T A ∪ twigs T Aᶜ) :=
  classification (cluster_tree a)

section Affine

variable {K : Type*} [NormedField K] (f : Fin 6 → K) {α : K} (hα : α ≠ 0) (β : K)

include hα in
theorem affine_ball (i j : Fin 6) :
    branchBall (fun k => α * f k + β) i j = branchBall f i j := by
  ext k
  simp only [branchBall,mem_filter,mem_univ,true_and,dist_eq_norm,add_sub_add_right_eq_sub,
    ← mul_sub,norm_mul,mul_le_mul_iff_right₀ (norm_pos_iff.mpr hα)]

include hα in
theorem affine_invariant :
    properBalls (fun k => α * f k + β) = properBalls f ∧
    clusterCuts (fun k => α * f k + β) = clusterCuts f := by
  have h : properBalls (fun k => α * f k + β) = properBalls f := by
    ext s
    simp only [proper_iff,affine_ball f hα β]
  exact ⟨h,by rw [clusterCuts,h,clusterCuts]⟩

end Affine
end TwistCompatibility.Genus2.Local.Topology
