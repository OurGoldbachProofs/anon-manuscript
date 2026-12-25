module
public import Layers

@[expose] public section
namespace ShortArcSpectral

/-- Rank table for separated points in arcs of width Q^(t-2). In the
second row of the disjunction the area alternative is unchanged even
if the one-dimensional alternative is removed entirely. -/
def Budget (u x t d p : ℝ) : Prop :=
  let z := 2-p
  ∃ k : ℝ, 0 ≤ k ∧ d+3-x ≤ 2*z+k ∧
    (k ≤ 2*p-z+t ∨ ∃ r : ℝ,
      (2*r = 2-z-k ∧
        4-u ≤ 2*z+k+max (2*r) (min u x+r+t/2-d) + (x+r+t/2-d)) ∨
      (r = 1+p-z-k ∧
        4-u ≤ 2*z+k+max (2*r+t) (x+r+t-d) + (x+r+t-d)))

theorem alternatives {u x t d p : ℝ} (hu : 0 ≤ u) (h : Budget u x t d p) :
    let F := u+x+t-d
    1-F ≤ p ∨ p+t ≤ 2*F ∨ 1+t ≤ 3*F := by
  unfold Budget at h
  dsimp only at h ⊢
  obtain ⟨k,hk,hcount,h3|⟨r,⟨hr,hc⟩|⟨hr,hc⟩⟩⟩ := h
  · left; linarith
  · right; left
    rcases le_total (2*r) (min u x+r+t/2-d) with h'|h'
    · rw [max_eq_right h'] at hc; linarith [min_le_right u x]
    · rw [max_eq_left h'] at hc; linarith
  · right; right
    rcases le_total (2*r+t) (x+r+t-d) with h'|h'
    · rw [max_eq_right h'] at hc; linarith
    · rw [max_eq_left h'] at hc; linarith

theorem arc_bound {ι : Type*} {u x t d : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hd : d ≤ t) (s : Finset ι) (w : ι → ℝ) (tot : ∑ i ∈ s, w i = 1)
    (pos : ∀ i ∈ s, 0 < w i) (atom : ∀ i ∈ s, w i ≤ 1/4+x/4)
    (test : ∀ a ⊆ s, 1/5 ≤ ∑ i ∈ a, w i → ∑ i ∈ a, w i ≤ 1/3 →
      Budget u x t d (2*∑ i ∈ a, w i)) :
    min (1/3) (1/5+t/2) ≤ u+x+t-d := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨a,hs,lo,hi⟩ := grouping s w pos tot (n := 4) (l := 1/5) (b := 1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => by linarith [atom i hi])
  rcases alternatives hu (test a hs lo hi) with h'|h'|h' <;> linarith

theorem volume {x t p : ℝ} (hp : 1-x ≤ p) (hk : 0 ≤ 3*p-2+t) :
    Budget 0 x t t p := by
  refine ⟨3*p-2+t, hk, by linarith, Or.inl ?_⟩
  linarith

theorem five_all {t p : ℝ} (ht : 1/10 ≤ t) (htop : t ≤ 4/15)
    (hp : p = 2/5 ∨ 4/5 ≤ p) : Budget 0 (1/5+t/2) t t p := by
  rcases hp with rfl|hp
  · refine ⟨0, by norm_num, by linarith, Or.inr ⟨1/5, Or.inl ⟨by norm_num, ?_⟩⟩⟩
    linarith [le_max_left (2*(1/5):ℝ) (min 0 (1/5+t/2)+1/5+t/2-t)]
  · exact volume (by linarith) (by linarith)

theorem three_all {t p : ℝ} (ht : 4/15 ≤ t) (hp : 2/3 ≤ p) :
    Budget 0 (max (1/3) (t/2)) t t p ∧
    2/3 ≤ 1/2+max (1/3) (t/2)/2 := by
  have hx := le_max_left (1/3:ℝ) (t/2)
  exact ⟨volume (by linarith) (by linarith),by linarith⟩

theorem occupancy {t x : ℝ} (hx : t/2 ≤ x) (hu : x ≤ 1) :
    t ≤ max 0 (t+2*1-2) ∧ t ≤ x+t/2 ∧ 1+x-t ≤ 2-t := by
  have h := le_max_right (0:ℝ) (t+2*1-2)
  exact ⟨by linarith, by linarith, by linarith⟩

noncomputable def twin (η : ℝ) := max (η/2) (η-1+band (1-η))

theorem short_twin {η : ℝ} (h : η ≤ 2/3) : twin η = η/2 := by
  unfold twin band
  exact max_eq_left (by
    have hm : max (5/8:ℝ) (min (2/3) (3/5+(1-η)/2)) ≤ 2/3 :=
      max_le (by norm_num) (min_le_left _ _)
    linarith)

theorem twin_thin {η β m d : ℝ}
    (hs : m+3*d ≤ β + max (max (1/3) (m-1/5)) d)
    (hd : 0 ≤ d) (hb : β < 1/5+3*d) (hη : 1/3 < η-twin η) :
    m+d < β+η-twin η := by
  rcases restricted_layer hs with h|h|h <;> linarith

theorem twin_switch (η : ℝ) :
    1/3 < η-twin η ↔ 13/15 < η := by
  unfold twin band
  constructor
  · intro h
    by_contra! he
    have hx : (2/3:ℝ) ≤ 3/5+(1-η)/2 := by linarith
    rw [min_eq_left hx, max_eq_right (by norm_num : (5/8:ℝ) ≤ 2/3)] at h
    linarith [le_max_right (η/2) (η-1+2/3)]
  · intro h
    rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt]
    apply max_lt
    · linarith
    · have hs := min_le_right (2/3:ℝ) (3/5+(1-η)/2)
      rcases le_total (5/8:ℝ) (min (2/3) (3/5+(1-η)/2)) with hh|hh
      · rw [max_eq_right hh]; linarith
      · rw [max_eq_left hh]; linarith

theorem focal_values :
    band (4/35) = 23/35 ∧ band (2/15) = 2/3 ∧
    twin (3/4) = 5/12 ∧ rowCost (3/4) ≥ 1/3 := by
  norm_num [band,twin,rowCost]

#print axioms alternatives
#print axioms arc_bound
#print axioms volume
#print axioms five_all
#print axioms three_all
#print axioms occupancy
#print axioms short_twin
#print axioms twin_thin
#print axioms twin_switch
#print axioms focal_values
end ShortArcSpectral
