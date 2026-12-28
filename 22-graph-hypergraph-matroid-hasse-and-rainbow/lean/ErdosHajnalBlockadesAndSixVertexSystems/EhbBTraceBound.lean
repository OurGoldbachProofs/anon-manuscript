import ErdosHajnalBlockadesAndSixVertexSystems.EhbBCleanPair
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAShattering
import Mathlib.Combinatorics.Pigeonhole

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

variable [Fintype V] [DecidableEq V]

/-- The distinct traces from A on B, including a possible empty trace. -/
noncomputable def rowPatterns (G : SimpleGraph V) (A B : Finset V) : Finset (Finset V) :=
  A.image (fun x => rowIn G x B)

theorem rowPatterns_shatters {G : SimpleGraph V} {A B T : Finset V}
    (h : (rowPatterns G A B).Shatters T) :
    T ⊆ B ∧ (traces G).Shatters T := by
  obtain ⟨Y,hy,ht⟩ := h.exists_superset
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  have htb : T ⊆ B := fun _ hz => (rowIn_spec.mp (ht hz)).1
  refine ⟨htb,?_⟩
  intro R hr
  obtain ⟨U,hu,e⟩ := h hr
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨N,hn,adj⟩ := traces_member G y
  refine ⟨N,hn,?_⟩
  rw [← e]
  ext z
  rw [Finset.mem_inter, Finset.mem_inter, adj, rowIn_spec]
  exact ⟨fun a => ⟨a.1,htb a.1,a.2⟩,fun a => ⟨a.1,a.2.2⟩⟩

/-- Sauer–Shelah with the size of the tested shore in place of the ambient order. -/
theorem rowPatterns_sauer {G : SimpleGraph V} (A B : Finset V) {d : ℕ}
    (hd : (traces G).vcDim ≤ d) :
    (rowPatterns G A B).card ≤ ∑ i ∈ Finset.range (d+1), B.card.choose i := by
  apply (Finset.card_le_card_shatterer _).trans
  simp_rw [← Finset.card_powersetCard]
  apply le_trans _ Finset.card_biUnion_le
  apply Finset.card_le_card
  intro T ht
  have h := rowPatterns_shatters (Finset.mem_shatterer.mp ht)
  exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (h.2.card_le_vcDim.trans hd)), Finset.mem_powersetCard.mpr ⟨h.1,rfl⟩⟩

theorem rowPatterns_polynomial {G : SimpleGraph V} (A : Finset V) {B : Finset V} {d : ℕ}
    (hd : (traces G).vcDim ≤ d) (hb : 0 < B.card) :
    (rowPatterns G A B).card ≤ (d+1) * B.card^d := by
  apply (rowPatterns_sauer A B hd).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (d+1), B.card^d := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hb
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]

omit [Fintype V] in
theorem rowPatterns_repeat {G : SimpleGraph V} {A B : Finset V} {q : ℕ}
    (ha : 0 < A.card) (h : (rowPatterns G A B).card * q ≤ A.card) :
    ∃ X ⊆ A, q ≤ X.card ∧ ∃ R ⊆ B, ∀ x ∈ X, rowIn G x B = R := by
  have he : ∀ x ∈ A, rowIn G x B ∈ rowPatterns G A B :=
    fun _ hx => Finset.mem_image.mpr ⟨_,hx,rfl⟩
  obtain ⟨R,hr,hR⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := fun x => rowIn G x B) he ((Finset.card_pos.mp ha).image _) h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hr
  exact ⟨_,Finset.filter_subset _ _,hR,_,fun _ h' => (rowIn_spec.mp h').1,
    fun _ h' => (Finset.mem_filter.mp h').2⟩

end Ehb
