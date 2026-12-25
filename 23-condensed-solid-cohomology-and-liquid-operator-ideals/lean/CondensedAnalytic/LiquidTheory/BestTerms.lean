import CondensedAnalytic.LiquidTheory.Rearrangement

/-! Removing the largest coefficients shifts the entire majorant,
including in the presence of ties. -/
noncomputable section
open Finset
namespace CondensedAnalytic.LiquidTheory.Spectrum
variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q : ℕ → ℝ} {b : ℝ} {n : ℕ}
open Filter Topology
open scoped Classical

def rest (x : ι → ℝ) (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 0 else x i

lemma rest_nonneg (hx : ∀ i, 0 ≤ x i) (s : Finset ι) : ∀ i, 0 ≤ rest x s i := by
  intro i
  unfold rest
  split
  · exact le_rfl
  · exact hx _

lemma Dominated.attained (h : Dominated x q) (hq : Tendsto q atTop (𝓝 0))
    {i : ι} (hi : 0 < x i) : ∃ m, ∀ j, x j ≤ x m := by
  obtain ⟨n,hn⟩ := (hq.eventually (gt_mem_nhds hi)).exists
  obtain ⟨s,_,hs⟩ := (h n).crop
  have him : i ∈ s := by_contra fun he => hn.not_ge (hs _ he)
  obtain ⟨m,_,hm⟩ := exists_max_image s x ⟨i,him⟩
  refine ⟨m, fun j => ?_⟩
  by_cases he : j ∈ s
  · exact hm _ he
  exact (hs j he).trans (hn.le.trans (hm i him))

lemma Dominated.remove (h : Dominated x q) (hn : ∀ n, 0 ≤ q n) {m : ι} (hm : ∀ i, x i ≤ x m) :
    Dominated (rest x {m}) (fun j => q (j+1)) := by
  intro j s hs
  have hi (i : ι) (he : i ∈ s) : i ≠ m ∧ q (j+1) < x i := by
    have hi := hs i he
    by_cases hu : i = m
    · subst i
      simp only [rest, mem_singleton, ↓reduceIte] at hi
      exact False.elim ((hn _).not_gt hi)
    · exact ⟨hu, by simpa only [rest, mem_singleton, ite_eq_right hu] using hi⟩
  rcases s.eq_empty_or_nonempty with rfl|⟨i,he⟩
  · simp
  have hms : m ∉ s := fun hms => (hi _ hms).1 rfl
  have ht : (insert m s).card ≤ j+1 := by
    apply h (j+1)
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact (hi i he).2.trans_le (hm i)
    exact (hi k hk).2
  rw [card_insert_of_notMem hms] at ht
  exact Nat.le_of_succ_le_succ ht

lemma rest_insert (s : Finset ι) (i : ι) : rest x (insert i s) = rest (rest x s) {i} := by
  ext j
  simp only [rest, mem_insert, mem_singleton]
  split_ifs <;> grind

theorem best_terms (h : Dominated x q) (hq : Tendsto q atTop (𝓝 0)) (hn : ∀ n, 0 ≤ q n)
    (n : ℕ) : ∃ s : Finset ι, s.card ≤ n ∧ Dominated (rest x s) (fun j => q (j+n)) := by
  induction n with
  | zero => exact ⟨∅, by simp, by simpa [show rest x ∅ = x by ext; simp [rest]] using h⟩
  | succ n ih =>
    obtain ⟨s,hs,hd⟩ := ih
    by_cases ha : ∃ i, 0 < rest x s i
    · obtain ⟨i,hi⟩ := ha
      obtain ⟨m,hm⟩ := hd.attained (hq.comp (tendsto_add_atTop_nat n)) hi
      refine ⟨insert m s, (card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
      rw [rest_insert]
      intro j
      dsimp only
      rw [show j+(n+1) = j+1+n by omega]
      exact hd.remove (fun j => hn _) hm j
    · push Not at ha
      refine ⟨s,hs.trans n.le_succ,fun j => of_crop ∅ (by simp) (fun i _ => ?_)⟩
      exact (ha i).trans (hn _)

theorem best_tail (h : Dominated x q) (hx : ∀ i, 0 ≤ x i)
    (hq : Summable q) (hn : ∀ n, 0 ≤ q n) (n : ℕ) :
    ∃ s : Finset ι, s.card ≤ n ∧ ∑' i, rest x s i ≤ ∑' j, q (j+n) := by
  obtain ⟨s,hs,hd⟩ := best_terms h hq.tendsto_atTop_zero hn n
  exact ⟨s, hs, (summable_transfer hd (rest_nonneg hx s)
    ((summable_nat_add_iff n).mpr hq) (fun _ => hn _)).2⟩

end CondensedAnalytic.LiquidTheory.Spectrum
