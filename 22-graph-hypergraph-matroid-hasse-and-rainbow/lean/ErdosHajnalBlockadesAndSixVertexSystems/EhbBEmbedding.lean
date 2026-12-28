import ErdosHajnalBlockadesAndSixVertexSystems.EhbBDemand
import ErdosHajnalBlockadesAndSixVertexSystems.EhbABase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- A bad-row criterion for greedy embedding. The input reservoirs may overlap. -/
theorem embed_reservoirs (H : SimpleGraph U) (G : SimpleGraph V) [Fintype U]
    (S : Finset V) (x₀ : V) {r q : ℕ} (hr : Fintype.card U < r) (hq : 0 < q)
    (good : ∀ B ⊆ S, r * q ≤ B.card → ∀ F, F = G ∨ F = Gᶜ →
      (badRows F S B r).card < q)
    (I : Finset U) (T : U → Finset V)
    (ht : ∀ i ∈ I, T i ⊆ S ∧ r ^ I.card * q ≤ (T i).card) :
    ∃ f, Respects H G I T f := by
  classical
  induction I using Finset.induction_on generalizing T with
  | empty => exact ⟨fun _ => x₀, by simp [Respects]⟩
  | @insert i I hi ih =>
    have hr' : 0 < r := by omega
    have hs : r * q ≤ r ^ (insert i I).card * q := by
      apply Nat.mul_le_mul_right
      exact Nat.le_self_pow (by simp [Finset.card_insert_of_notMem hi]) _
    let D := fun j => badRows (demand H G i j) S (T j) r
    have hd : (I.biUnion D).card < (T i).card := by
      refine lt_of_le_of_lt (Finset.card_biUnion_le_card_mul I D q ?_) ?_
      · intro j hj
        obtain ⟨h1,h2⟩ := ht j (Finset.mem_insert_of_mem hj)
        exact (good _ h1 (hs.trans h2) _ (demand_cases _ _ i j)).le
      · exact (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt I.card_le_univ hr) hq).trans_le
          (hs.trans (ht i (Finset.mem_insert_self _ _)).2)
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hd
    have hxS := (ht i (Finset.mem_insert_self _ _)).1 hx
    let B := fun j => rowIn (demand H G i j) x (T j)
    have hB : ∀ j ∈ I, B j ⊆ S ∧ r ^ I.card * q ≤ (B j).card := by
      intro j hj
      obtain ⟨h1,h2⟩ := ht j (Finset.mem_insert_of_mem hj)
      refine ⟨fun _ hy => h1 (rowIn_spec.mp hy).1, ?_⟩
      have h3 : (T j).card ≤ r * (B j).card := by
        by_contra! hh
        exact hx' (Finset.mem_biUnion.mpr ⟨j, hj, badRows_spec.mpr ⟨hxS, hh⟩⟩)
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc] at h2
      exact Nat.le_of_mul_le_mul_left (h2.trans h3) hr'
    obtain ⟨f,hf⟩ := ih B hB
    exact ⟨_, respects_insert hi hx hf⟩

theorem respects_embedding [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    {T : U → Finset V} {f : U → V} (h : Respects H G Finset.univ T f) :
    Nonempty (SimpleGraph.Embedding H G) := by
  have h' := fun i j => h.2 i (Finset.mem_univ _) j (Finset.mem_univ _)
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact (h' i j hn).1 he
  refine ⟨⟨⟨f, inj⟩, ?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ H.Adj i j
  by_cases e : i = j
  · subst j
    simp
  · exact (h' i j e).2

/-- Either color may occur. No disjointness is presumed at this stage. -/
theorem sparse_rows_of_free [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {S : Finset V} {r q : ℕ}
    (hr : Fintype.card U < r) (hq : 0 < q)
    (hs : r ^ Fintype.card U * q ≤ S.card) :
    ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ A ⊆ S, ∃ B ⊆ S,
      q ≤ A.card ∧ r * q ≤ B.card ∧ SparseRows F A B r := by
  by_contra h
  have good : ∀ B ⊆ S, r * q ≤ B.card → ∀ F, F = G ∨ F = Gᶜ →
      (badRows F S B r).card < q := by
    intro B hB hb F hF
    by_contra! h'
    exact h ⟨F, hF, _, fun _ hx => (badRows_spec.mp hx).1, B, hB, h', hb,
      fun _ hx => (badRows_spec.mp hx).2⟩
  obtain ⟨x, _⟩ := Finset.card_pos.mp ((Nat.mul_pos (Nat.pow_pos (by omega : 0 < r)) hq).trans_le hs)
  obtain ⟨f, hf'⟩ := embed_reservoirs H G S x hr hq good Finset.univ (fun _ => S)
    (fun _ _ => ⟨Finset.Subset.refl _, by simpa only [Finset.card_univ] using hs⟩)
  exact hf (respects_embedding hf')

end Ehb
