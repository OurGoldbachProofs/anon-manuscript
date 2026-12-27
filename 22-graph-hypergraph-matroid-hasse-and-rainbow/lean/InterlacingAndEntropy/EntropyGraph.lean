module
public import InterlacingAndEntropy.EntropyKahn
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def independentSets : Finset (Finset V) := univ.filter fun s => G.IsIndepSet s

omit [DecidableEq V] in
theorem neighbor_card (s : Finset V) (j : V) (h : ∀ k, G.Adj j k → k ∈ s) :
    #{i : s | G.Adj j i} = G.degree j := by
  rw [← G.card_neighborFinset_eq_degree]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro i hi
    have ha := (G.mem_neighborFinset _ _).mp hi
    exact ⟨⟨i,h i ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩

theorem mem_independent {I J : Type} [Fintype I] [Fintype J] {N : J → Finset I}
    {f : (I → Bool) × (J → Bool)} (h : ∀ j, f.2 j = true → ∀ i ∈ N j, f.1 i = false) :
    f ∈ independent N := mem_filter.mpr ⟨mem_univ _, h⟩

theorem kahn_graph_power (hb : G.IsBipartite) {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) :
    #(independentSets G) ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V := by
  obtain ⟨a,b,h⟩ := hb.exists_isBipartiteWith
  let s := a.toFinset
  let t := b.toFinset
  have hst : G.IsBipartiteWith s t := by simpa [s,t] using h
  have hall (i : V) : i ∈ s ∨ i ∈ t := by
    obtain ⟨j, hj⟩ := (G.degree_pos_iff_exists_adj i).mp (by rw [hr i]; exact hd)
    exact (hst.mem_of_adj hj).imp And.left And.left
  have hc : Fintype.card V = Fintype.card s + Fintype.card t := by
    have he : s ∪ t = univ := by ext i; simp [hall i]
    rw [Fintype.card_coe, Fintype.card_coe,
      ← card_union_of_disjoint (disjoint_coe.mp hst.disjoint), he, card_univ]
  let N (j : t) := univ.filter fun i : s => G.Adj j i
  let _ : DecidableEq s := fun _ _ => Classical.propDecidable _
  have hl (i : s) : #{j | i ∈ N j} = d := by
    have he : (univ.filter fun j : t => i ∈ N j) = univ.filter fun j : t => G.Adj i j := by
      ext j
      simp [N, SimpleGraph.adj_comm]
    rw [he, neighbor_card G t i (fun _ h' => hst.mem_of_mem_adj i.prop h'), hr i]
  have ht (j : t) : #(N j) = d := by
    rw [← hr j]
    exact neighbor_card G s j (fun _ h' => hst.symm.mem_of_mem_adj j.prop h')
  rw [hc]
  refine le_trans (Nat.pow_le_pow_left ?_ _) (kahn N hd hl ht)
  let f (u : Finset V) : (s → Bool) × (t → Bool) :=
    (fun i => decide (i.val ∈ u), fun j => decide (j.val ∈ u))
  apply card_le_card_of_injOn f
  · intro u hu
    have hu' := (mem_filter.mp hu).2
    refine mem_independent (f := f u) (N := N) (fun j hj i hi => ?_)
    have ha := (mem_filter.mp hi).2
    have hj' : j.val ∈ u := of_decide_eq_true hj
    have hi' : i.val ∉ u := fun h' => hu' hj' h' ha.ne ha
    simp [f, hi']
  · intro u _ v _ he
    ext i
    rcases hall i with hi | hi
    · simpa [f] using congrFun (congrArg Prod.fst he) ⟨i, hi⟩
    · simpa [f] using congrFun (congrArg Prod.snd he) ⟨i, hi⟩

theorem kahn_graph (hb : G.IsBipartite) {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) :
    (#(independentSets G) : ℝ) ≤ (2 ^ (d + 1) - 1 : ℝ) ^ (Fintype.card V / (2 * d : ℝ)) := by
  have hp := (sub_pos.mpr (two_power d)).le
  have ht : (1 : ℕ) ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
  rw [div_eq_mul_inv, Real.rpow_natCast_mul hp, Real.le_rpow_inv_iff_of_pos
    (Nat.cast_nonneg _) (pow_nonneg hp _) (by positivity),
    ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Real.rpow_natCast]
  have h := Nat.cast_le (α := ℝ) |>.mpr (kahn_graph_power G hb hd hr)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub ht, Nat.cast_pow, Nat.cast_one] at h
  exact h

theorem kahn_graph_zero (h : G.IsRegularOfDegree 0) :
    #(independentSets G) = 2 ^ Fintype.card V := by
  rw [← Fintype.card_finset, ← card_univ, independentSets, card_filter_eq_iff]
  intro s _ i _ j _ _ ha
  have hh := (G.degree_pos_iff_exists_adj i).mpr ⟨j, ha⟩
  exact hh.ne' (h i)

end InterlacingAndEntropy.Entropy
