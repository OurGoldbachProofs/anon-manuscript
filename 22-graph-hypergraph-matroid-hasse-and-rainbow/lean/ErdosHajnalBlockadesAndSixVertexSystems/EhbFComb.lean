import ErdosHajnalBlockadesAndSixVertexSystems.EhbBDemand
import ErdosHajnalBlockadesAndSixVertexSystems.EhbABase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {C D F : Finset V} {m : ℕ}

section
variable [DecidableEq V]

noncomputable def coveredBy (G : SimpleGraph V) (F D : Finset V) : Finset V :=
  F.biUnion (fun x => rowIn G x D)

theorem coveredBy_mem {y : V} :
    y ∈ coveredBy G F D ↔ ∃ x ∈ F, y ∈ D ∧ G.Adj x y := by
  simp only [coveredBy, Finset.mem_biUnion, rowIn_spec]

theorem coveredBy_sub (G : SimpleGraph V) (F D : Finset V) : coveredBy G F D ⊆ D := by
  intro y hy
  obtain ⟨_, _, hd, _⟩ := coveredBy_mem.mp hy
  exact hd

theorem coveredBy_mono (G : SimpleGraph V) (D : Finset V) (h : F ⊆ C) :
    coveredBy G F D ⊆ coveredBy G C D := by
  intro y hy
  obtain ⟨x, hx, hd, he⟩ := coveredBy_mem.mp hy
  exact coveredBy_mem.mpr ⟨x, h hx, hd, he⟩

theorem coveredBy_cap (cap : ∀ a ∈ F, (rowIn G a D).card ≤ m) :
    (coveredBy G F D).card ≤ F.card * m := by
  unfold coveredBy
  exact Finset.card_biUnion_le.trans <| by
    simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum cap

noncomputable def tooth (G : SimpleGraph V) (F D : Finset V) (x : V) : Finset V :=
  coveredBy G F D \ coveredBy G (F.erase x) D

theorem tooth_spec {x y : V} (h : y ∈ tooth G F D x) :
    y ∈ D ∧ G.Adj x y ∧ ∀ z ∈ F, z ≠ x → ¬ G.Adj z y := by
  obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨z, hz, hd, he⟩ := coveredBy_mem.mp hy
  have ha : ∀ u ∈ F, u ≠ x → ¬ G.Adj u y :=
    fun u hu hn' e => hn (coveredBy_mem.mpr ⟨u, Finset.mem_erase.mpr ⟨hn', hu⟩, hd, e⟩)
  have heq : z = x := Classical.byContradiction (fun e => ha _ hz e he)
  exact ⟨hd, heq ▸ he, ha⟩

theorem coveredBy_insert (G : SimpleGraph V) (F D : Finset V) (x : V) :
    coveredBy G (insert x F) D \ coveredBy G F D = rowIn G x (D \ coveredBy G F D) := by
  ext b
  rw [Finset.mem_sdiff, rowIn_spec, Finset.mem_sdiff]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨z, hz, hb, he⟩ := coveredBy_mem.mp h
    rcases Finset.mem_insert.mp hz with rfl | h'
    · exact ⟨⟨hb, hn⟩, he⟩
    · exact (hn (coveredBy_mem.mpr ⟨z, h', hb, he⟩)).elim
  · rintro ⟨⟨hb, hn⟩, he⟩
    exact ⟨coveredBy_mem.mpr ⟨x, Finset.mem_insert_self _ _, hb, he⟩, hn⟩

/-- Maximize twice the covered volume minus the charge for the selected
vertices. Deleting a vertex prices its exclusive tooth, while adding one
bounds all residual rows. -/
theorem half_comb (G : SimpleGraph V) (C D : Finset V) (m : ℕ) :
    ∃ F ⊆ C, (∀ a ∈ F, m ≤ 2 * (tooth G F D a).card) ∧
      ∀ a ∈ C, (rowIn G a (D \ coveredBy G F D)).card ≤ m / 2 := by
  let score (T : Finset V) : ℤ := 2 * (coveredBy G T D).card - (m : ℤ) * T.card
  obtain ⟨F, hF, hm⟩ := Finset.exists_max_image C.powerset score
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hfc := Finset.mem_powerset.mp hF
  refine ⟨F, hfc, ?_, ?_⟩
  · intro a ha
    have hsub := Finset.erase_subset a F
    have h := hm (F.erase a) (Finset.mem_powerset.mpr (hsub.trans hfc))
    have vol := Finset.card_sdiff_add_card_eq_card (coveredBy_mono G D hsub)
    unfold score at h
    rw [← Finset.card_erase_add_one ha, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
    unfold tooth
    omega
  · intro a ha
    have hsub := Finset.subset_insert a F
    have h := hm (insert a F) (Finset.mem_powerset.mpr (Finset.insert_subset ha hfc))
    have vol := Finset.card_sdiff_add_card_eq_card (coveredBy_mono G D hsub)
    rw [coveredBy_insert] at vol
    unfold score at h
    have hp := Nat.mul_le_mul_left m (Finset.card_insert_le a F)
    rw [Nat.mul_add, Nat.mul_one] at hp
    rw [← Nat.cast_mul, ← Nat.cast_mul] at h
    omega

end

end Ehb
