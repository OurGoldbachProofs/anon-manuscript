import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A permutation-invariant formulation of decreasing rearrangement.
Strict superlevel sets handle ties, zero padding, and arbitrary index sets. -/
noncomputable section
open Finset
namespace CondensedAnalytic.LiquidTheory.Spectrum
variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q : ℕ → ℝ} {b : ℝ} {n : ℕ}

def AtMost (x : ι → ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∀ s : Finset ι, (∀ i ∈ s, b < x i) → s.card ≤ n

def Dominated (x : ι → ℝ) (q : ℕ → ℝ) : Prop := ∀ n, AtMost x n (q n)

theorem AtMost.crop (h : AtMost x n b) :
    ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, i ∉ s → x i ≤ b := by
  classical
  have hf : {i | b < x i}.Finite := by
    by_contra hinf
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hinf (n+1)
    exact Nat.not_succ_le_self n (he.ge.trans (h s (fun i hi => hs hi)))
  exact ⟨hf.toFinset, h _ (by simp), fun i hi => le_of_not_gt (fun a => hi (hf.mem_toFinset.mpr a))⟩

theorem of_crop (s : Finset ι) (hs : s.card ≤ n) (h : ∀ i, i ∉ s → x i ≤ b) :
    AtMost x n b := by
  intro u hu
  refine (card_le_card (show u ⊆ s from ?_)).trans hs
  intro i hi
  by_contra he
  exact (hu i hi).not_ge (h i he)

theorem AtMost.mono {m : ℕ} {c : ℝ} (h : AtMost x n b) (hm : n ≤ m) (hc : b ≤ c) :
    AtMost x m c :=
  fun s hs => (h s (fun i hi => hc.trans_lt (hs i hi))).trans hm

theorem AtMost.restrict (h : AtMost x n b) (e : κ ↪ ι) :
    AtMost (fun j => x (e j)) n b := by
  intro s hs
  rw [← card_map e]
  apply h
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact hs j hj

theorem Dominated.exchange (e : κ ≃ ι) :
    Dominated (fun j => x (e j)) q ↔ Dominated x q := by
  constructor
  · intro h n
    simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using (h n).restrict e.symm.toEmbedding
  · exact fun h n => (h n).restrict e.toEmbedding

theorem Dominated.sorted {m : ℕ} {x : Fin m → ℝ} (h : Dominated x q)
    (hx : Antitone x) (i : Fin m) : x i ≤ q i := by
  by_contra! hi
  have hj := (Tuple.lt_card_gt_iff_apply_gt_of_antitone hx).mpr hi
  exact hj.not_ge (h i (univ.filter fun j => q i < x j)
    (fun j hj => (mem_filter.mp hj).2))

theorem dominated_nat_iff {x : ℕ → ℝ} (hx : Antitone x) :
    Dominated x q ↔ ∀ n, x n ≤ q n := by
  constructor
  · intro h n
    by_contra! hi
    have hm := h n (range (n+1)) fun i ho => hi.trans_le (hx (Nat.le_of_lt_succ (mem_range.mp ho)))
    simp only [card_range, Nat.not_succ_le_self] at hm
  · intro h n
    apply of_crop (range n) (card_range n).le
    intro i hi
    exact (hx (le_of_not_gt (mt mem_range.mpr hi))).trans (h n)

theorem finite_majorization (h : Dominated x q) (s : Finset ι)
    {φ : ℝ → ℝ} (hφ : ∀ i, ∀ a, x i ≤ a → φ (x i) ≤ φ a) :
    ∑ i ∈ s, φ (x i) ≤ ∑ j ∈ range s.card, φ (q j) := by
  let f := fun j : Fin s.card => x (s.equivFin.symm j)
  let e : Fin s.card ≃ s := (Tuple.sortDesc f).trans s.equivFin.symm
  let g : Fin s.card ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : Antitone (fun j => x (g j)) := Tuple.antitone_sortDesc f
  have hh : Dominated (fun j => x (g j)) q := fun n => (h n).restrict g
  erw [← sum_finset_coe (fun i => φ (x i)) s, ← Equiv.sum_comp e (fun i : s => φ (x i)),
    ← Fin.sum_univ_eq_sum_range (fun j => φ (q j))]
  exact sum_le_sum fun j _ => hφ (g j) _ (hh.sorted hg j)

theorem summable_transfer (h : Dominated x q) (hx : ∀ i, 0 ≤ x i)
    (hq : Summable q) (hn : ∀ n, 0 ≤ q n) : Summable x ∧ ∑' i, x i ≤ ∑' n, q n := by
  have hb (s : Finset ι) : ∑ i ∈ s, x i ≤ ∑' n, q n :=
    (finite_majorization h s (φ := id) (fun _ _ h => h)).trans
      (hq.sum_le_tsum _ (fun i _ => hn i))
  exact ⟨summable_of_sum_le hx hb, Real.tsum_le_of_sum_le hx hb⟩

end CondensedAnalytic.LiquidTheory.Spectrum
