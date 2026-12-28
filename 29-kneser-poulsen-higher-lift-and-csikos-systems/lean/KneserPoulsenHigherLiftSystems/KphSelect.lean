import KneserPoulsenHigherLiftSystems.KphShell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Ratio

variable {ι E : Type*} [PseudoMetricSpace E]

/-- At the target, discard balls contained in a strictly larger one.
Negating the marks reverses the containment test for intersections. -/
def Keep (q : ι → E) (r : ι → ℝ) (i : ι) : Prop :=
  ∀ j, r j - r i ≤ dist (q i) (q j)

theorem keep_cover [Fintype ι] (q : ι → E) (r : ι → ℝ) (i : ι) :
    ∃ j : {j // Keep q r j}, r i + dist (q i) (q j) ≤ r j := by
  classical
  let F := Finset.univ.filter fun j => r i + dist (q i) (q j) ≤ r j
  have h : i ∈ F := by simp [F]
  obtain ⟨j,hj,hm⟩ := F.exists_max_image r ⟨i,h⟩
  have a := (Finset.mem_filter.mp hj).2
  refine ⟨⟨j,?_⟩,a⟩
  intro k
  by_contra! hc
  have hk : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by linarith only [dist_triangle (q i) (q j) (q k),a,hc]⟩
  linarith only [hm k hk,hc,dist_nonneg (x := q j) (y := q k)]

def Controlled (p : ι → E) (r : ι → ℝ) (l : ℝ) : Prop :=
  ∀ i j, |r i-r j| ≤ l * dist (p i) (p j)

theorem kept_radii {p q : ι → E} {l : ℝ}
    (hc : ∀ i j, dist (q i) (q j) ≤ l * dist (p i) (p j)) (r : ι → ℝ) :
    Controlled (fun i : {i // Keep q r i} => p i) (fun i => r i) l := by
  intro i j
  apply abs_le.mpr
  have a := i.property j
  have b := j.property i
  rw [dist_comm] at b
  constructor <;> linarith only [a,b,hc i j]

/-- A separated subfamily with a radius-dependent covering bound. -/
def Separated (p : ι → E) (r : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 16*r i < dist (p i) (p j)

theorem representatives [Fintype ι] {n : ℕ} {l : ℝ} {p : ι → E} {r : ι → ℝ}
    (hl : Small n l) (hr : ∀ i, 0 < r i) (hc : Controlled p r l) :
    ∃ S : Finset ι, Separated p r S ∧ ∀ i, ∃ j : S,
      dist (p i) (p j) ≤ 18*r i := by
  classical
  let F := (Finset.univ : Finset (Finset ι)).filter (Separated p r)
  have hem : ∅ ∈ F := by simp [F,Separated]
  obtain ⟨S,hS,hm⟩ := F.exists_max_image Finset.card ⟨∅,hem⟩
  have hs := (Finset.mem_filter.mp hS).2
  refine ⟨S,hs,?_⟩
  intro i
  by_contra! hx
  have hi : i ∉ S := by
    intro h
    have := hx ⟨i,h⟩
    simp only [dist_self] at this
    linarith only [this,hr i]
  have hnew : Separated p r (insert i S) := by
    intro j hj k hk hne
    rcases Finset.mem_insert.mp hj with rfl | jmem <;>
      rcases Finset.mem_insert.mp hk with rfl | kmem
    · exact (hne rfl).elim
    · have h := hx ⟨k,kmem⟩
      linarith only [h,hr j]
    · have h := hx ⟨j,jmem⟩
      have hh := (abs_le.mp (hc j k)).2
      have hmul := mul_le_mul_of_nonneg_right hl.le (dist_nonneg (x := p j) (y := p k))
      rw [dist_comm] at h
      linarith only [h,hh,hmul,hr k]
    · exact hs j jmem k kmem hne
  exact (Finset.card_lt_card (Finset.ssubset_insert hi)).not_ge
    (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnew⟩))

def Near (p : ι → E) {S : Finset ι} (j : S) (i : ι) : Prop :=
  ∀ k : S, dist (p i) (p j) ≤ dist (p i) (p k)

theorem closest {p : ι → E} {r : ι → ℝ} {S : Finset ι}
    (h : ∀ i, ∃ j : S, dist (p i) (p j) ≤ 18*r i) (i : ι) : ∃ j : S, Near p j i := by
  obtain ⟨j,-⟩ := h i
  obtain ⟨k,-,hk⟩ := (Finset.univ : Finset S).exists_min_image
    (fun k => dist (p i) (p k)) ⟨j,Finset.mem_univ _⟩
  exact ⟨k,fun a => hk a (Finset.mem_univ _)⟩

theorem outermost [Fintype ι] (p : ι → E) {S : Finset ι} (j : S) :
    ∃ i, Near p j i ∧ ∀ k, Near p j k → dist (p k) (p j) ≤ dist (p i) (p j) := by
  classical
  let T := Finset.univ.filter (Near p j)
  have h : j.val ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => by rw [dist_self]; exact dist_nonneg⟩
  obtain ⟨i,hi,hm⟩ := T.exists_max_image (fun x => dist (p x) (p j)) ⟨_,h⟩
  exact ⟨i,(Finset.mem_filter.mp hi).2,
    fun k hk => hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩

theorem near_dist {n : ℕ} {l : ℝ} {p : ι → E} {r : ι → ℝ} {S : Finset ι}
    (hl : Small n l) (hr : ∀ i, 0 < r i) (hc : Controlled p r l)
    (h : ∀ i, ∃ j : S, dist (p i) (p j) ≤ 18*r i)
    {j : S} {i : ι} (hj : Near p j i) : dist (p i) (p j) ≤ 20*r j := by
  obtain ⟨k,hk⟩ := h i
  have hm := mul_le_mul_of_nonneg_right hl.le (dist_nonneg (x := p i) (y := p j))
  linarith only [hm,hj k,hk,(abs_le.mp (hc i j)).2,hr j]

end Ratio

end KneserPoulsenHigherLiftSystems
