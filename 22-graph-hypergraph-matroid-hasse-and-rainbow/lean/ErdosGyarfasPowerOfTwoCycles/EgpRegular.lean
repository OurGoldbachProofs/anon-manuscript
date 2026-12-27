import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem connectedTwo (h : G.Connected) (d : ∀ x, G.degree x = 2)
    {n : ℕ} (c : HasCycle G n) : n = Fintype.card V := by
  obtain ⟨hn, ⟨f⟩⟩ := c
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at f ⊢
  classical
  have hc (i : Fin (k+3)) :
      ((SimpleGraph.cycleGraph (k+3)).neighborFinset i).image f = G.neighborFinset (f i) := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro j hj
      exact (G.mem_neighborFinset _ _).mpr
        (f.toHom.map_rel' ((SimpleGraph.mem_neighborFinset _ _ _).mp hj))
    · rw [Finset.card_image_of_injective _ (show Function.Injective f from f.injective), SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_degree_three_le, d]
  have hs : Function.Surjective f := by
    intro y
    by_contra hy
    obtain ⟨p⟩ := h.preconnected (f 0) y
    obtain ⟨e, _, ⟨i, hi⟩, ho⟩ := p.exists_boundary_dart (Set.range f) ⟨0, rfl⟩ hy
    have hm := (G.mem_neighborFinset _ _).mpr e.adj
    rw [← hi, ← hc] at hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact ho ⟨j,hj⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f ⟨f.injective,hs⟩)

theorem degreeTwoWall (n : ℕ) (hn : 3 ≤ n) (hnp : ∀ k : ℕ, 2 ≤ k → n ≠ 2^k) :
    (∀ x, (SimpleGraph.cycleGraph n).degree x = 2) ∧
    ¬ HasPowerOfTwoCycle (SimpleGraph.cycleGraph n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hnp ⊢
  have d : ∀ x, (SimpleGraph.cycleGraph (m+3)).degree x = 2 :=
    fun _ => SimpleGraph.cycleGraph_degree_three_le
  refine ⟨d, ?_⟩
  rintro ⟨k,hk,c⟩
  apply hnp k hk
  simpa using (connectedTwo SimpleGraph.connected_cycleGraph_add_one d c).symm

theorem oddWall (n : ℕ) (hn : 3 ≤ n) (odd : Odd n) :
    ¬ HasPowerOfTwoCycle (SimpleGraph.cycleGraph n) := by
  apply (degreeTwoWall n hn ?_).2
  intro k hk he
  subst n
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨u, hu⟩ := odd
  rw [pow_succ] at hu
  omega

theorem sixWall : ¬ HasPowerOfTwoCycle (SimpleGraph.cycleGraph 6) := by
  apply (degreeTwoWall 6 (by decide) ?_).2
  intro k hk
  rcases eq_or_lt_of_le hk with h | h
  · subst k
    decide
  · have : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) h
    omega

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.connectedTwo
#print axioms ErdosGyarfasPowerOfTwoCycles.degreeTwoWall
#print axioms ErdosGyarfasPowerOfTwoCycles.oddWall
#print axioms ErdosGyarfasPowerOfTwoCycles.sixWall
