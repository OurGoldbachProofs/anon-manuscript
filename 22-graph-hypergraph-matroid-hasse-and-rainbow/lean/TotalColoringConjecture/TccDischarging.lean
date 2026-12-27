import TotalColoringConjecture.TccDiamond

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

def mark (d : ℕ) : ℕ := if d = 0 then 0 else 1

noncomputable def orderOfSupport (G : SimpleGraph V) := ∑ x, mark (deg G x)

def MadLess (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ H ≤ G, (∃ x y, H.Adj x y) → b * (∑ x, deg H x) < a * orderOfSupport H

theorem forestBudget (h : G.IsAcyclic) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ orderOfSupport G := by
  classical
  by_cases e : Nonempty G.support
  · have c := (h.induce G.support).ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      SimpleGraph.card_edgeSet,SimpleGraph.card_edgeFinset_induce_support] at c
    have q : orderOfSupport G = Fintype.card G.support := by
      rw [Fintype.card_subtype (· ∈ G.support)]
      unfold orderOfSupport
      have r := Finset.sum_boole (R := ℕ) (fun x => x ∈ G.support) Finset.univ
      rw [Nat.cast_id] at r
      rw [← r]
      apply Finset.sum_congr rfl
      intro x _
      simp only [mark,deg_eq,← G.degree_pos_iff_mem_support]
      split <;> split <;> omega
    rw [q]
    omega
  have z : G = ⊥ := by
    ext x y
    exact ⟨fun t => (e ⟨⟨x,t.mem_support_left⟩⟩).elim,fun t => t.elim⟩
  have q : G.edgeFinset.card = 0 := by simp [z]
  omega

noncomputable def cutLow (G : SimpleGraph V) (m : ℕ) :=
  crossing G (fun x => deg G x ≤ m)

noncomputable def inflow (G : SimpleGraph V) (m : ℕ) (x : V) :=
  if deg G x ≤ m then deg (cutLow G m) x else 0

noncomputable def outflow (G : SimpleGraph V) (m : ℕ) (x : V) :=
  if deg G x ≤ m then 0 else deg (cutLow G m) x

theorem flow (G : SimpleGraph V) (m : ℕ) [DecidableRel (cutLow G m).Adj] :
    (∑ x, inflow G m x) = (cutLow G m).edgeFinset.card ∧
    (∑ x, inflow G m x) = ∑ x, outflow G m x := by
  classical
  let A := Finset.univ.filter fun x => deg G x ≤ m
  let B := Finset.univ.filter fun x => ¬ deg G x ≤ m
  have h : (cutLow G m).IsBipartiteWith (↑A : Set V) (↑B : Set V) := by
    constructor
    · rw [Set.disjoint_left]
      simp [A,B]
    intro x y r
    simpa only [A,B,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] using r.2
  have p := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges h
  have q := SimpleGraph.isBipartiteWith_sum_degrees_eq h
  unfold A B at *
  rw [Finset.sum_filter] at p
  rw [Finset.sum_filter,Finset.sum_filter] at q
  unfold inflow outflow
  simp only [deg_eq,ite_not] at p q ⊢
  exact ⟨p,q⟩

theorem cutBound (G : SimpleGraph V) (m : ℕ) (x : V) : deg (cutLow G m) x ≤ deg G x :=
  deg_mono (H := cutLow G m) (G := G) (fun _ _ a => a.1) x

theorem allAcross {x : V} {m : ℕ} (a : deg G x ≤ m)
    (b : ∀ y, G.Adj x y → m < deg G y) : deg (cutLow G m) x = deg G x := by
  apply le_antisymm (cutBound _ _ _)
  apply Finset.card_le_card
  intro y hy
  have q := memnb.mp hy
  exact memnb.mpr ⟨q,.inl ⟨a,not_le.mpr (b y q)⟩⟩

theorem discharge {m r b c : ℕ} {weight : V → ℕ} (forest : (cutLow G r).IsAcyclic)
    (point : ∀ x, weight x + outflow G m x + c * mark (deg (cutLow G r) x) ≤
      b * deg G x + inflow G m x + c * inflow G r x) :
    (∑ x, weight x) ≤ b * ∑ x, deg G x := by
  classical
  have t := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at t
  rw [(flow G m).2,(flow G r).1] at t
  have q := Nat.mul_le_mul_left c (forestBudget forest)
  unfold orderOfSupport at *
  omega

structure Critical (G : SimpleGraph V) (L : Lists V k) : Prop where
  degree : ∀ x, deg G x ≤ 6
  fail : ¬ FromLists G L
  smaller : ∀ H < G, FromLists H L

variable {L : Lists V k}

theorem Critical.sum (h : Critical G L) {x y : V} (q : G.Adj x y)
    (p : 2*deg G x < k) : k < deg G x + deg G y := by
  by_contra! b
  exact h.fail (restore q p b (h.smaller _ (cut_lt q)))

theorem Critical.structureLow {r : ℕ} (h : Critical G L) (a : k = r+5) (b : r ≤ 3) :
    (cutLow G r).IsAcyclic ∧
    ∀ x, (deg G x = 0 ∨ r ≤ deg G x) ∧
      (deg G x ≤ r → deg (cutLow G r) x = deg G x) ∧
      (0 < deg (cutLow G r) x → deg G x = r ∨ deg G x = 6) := by
  have y6 : ∀ {x y}, G.Adj x y → deg G x ≤ r → deg G x = r ∧ deg G y = 6 := by
    intro x y q t
    have := h.sum q (by omega)
    have := h.degree y
    omega
  constructor
  · apply noAlternator (G := G) (J := cutLow G r) (S := fun x => deg G x ≤ r)
      (fun _ _ q => q.1) _ (fun x hx => by omega)
      (fun _ _ q => q.2) _ h.fail h.smaller
    · intro x y q t u
      have := y6 q t
      omega
    · intro x y q
      rcases q.2 with ⟨u,_⟩|⟨_,u⟩
      · have := y6 q.1 u; omega
      · have := y6 q.1.symm u; omega
  intro x
  refine ⟨?_,?_,?_⟩
  · by_contra! z
    obtain ⟨y,q⟩ := Finset.card_pos.mp (show 0 < deg G x by omega)
    have := y6 (memnb.mp q) (by omega)
    omega
  · intro t
    exact allAcross t fun y q => by have := y6 q t; omega
  · intro t
    obtain ⟨y,q⟩ := Finset.card_pos.mp t
    have p := memnb.mp q
    rcases p.2 with ⟨u,_⟩|⟨_,u⟩
    · exact .inl (y6 p.1 u).1
    · exact .inr (y6 p.1.symm u).2

end TotalColoringConjecture
