import CaccettaHaggkvistFlagAlgebraSystems.ChcIndPair
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} (A : V → V → Prop)

/-- An independent set in the underlying undirected graph. -/
def Independent (s : Finset V) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ A x y

variable [Fintype V]

/-- Maximum cardinality of an independent set. -/
noncomputable def alpha : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (Independent A)).sup Finset.card

theorem alpha_le_iff {k : ℕ} :
    alpha A ≤ k ↔ ∀ s, Independent A s → s.card ≤ k := by
  classical
  simp [alpha, Finset.sup_le_iff]

theorem alpha_attained : ∃ s, Independent A s ∧ s.card = alpha A := by
  classical
  let F := Finset.univ.powerset.filter (Independent A)
  have he : (∅ : Finset V) ∈ F := by simp [F, Independent]
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image F Finset.card ⟨_,he⟩
  exact ⟨s,(Finset.mem_filter.mp hs).2,le_antisymm (Finset.le_sup hs) (Finset.sup_le hm)⟩

namespace IndTwo

/-- Every two distinct points are joined in some direction. -/
def Clique {W : Type} (B : W → W → Prop) (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → B x y ∨ B y x

variable {A}

theorem clique_of_common_nonadjacent (ha : alpha A ≤ 2) {s : Finset V} (v : V)
    (hs : ∀ x ∈ s, CSS.gap A v x) : Clique A s := by
  classical
  intro x hx y hy ne
  have hxv := hs x hx
  have hyv := hs y hy
  by_contra hn
  have ni : Independent A {x,y,v} := by
    intro a ha' b hb' hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact fun e => hn (.inl e)
    · exact hxv.2.2
    · exact fun e => hn (.inr e)
    · exact (hab rfl).elim
    · exact hyv.2.2
    · exact hxv.2.1
    · exact hyv.2.1
    · exact (hab rfl).elim
  have hh := (alpha_le_iff A).mp ha _ ni
  simp [ne,hxv.1,hyv.1] at hh

theorem tournament_sink {W : Type} {B : W → W → Prop} (ho : Oriented B)
    (ht : ¬ Triangle B) {s : Finset W} (hc : Clique B s) (hs : s.Nonempty) :
    ∃ v ∈ s, ∀ x ∈ s, ¬ B v x := by
  obtain ⟨v,hv,hm⟩ := Finset.exists_min_image s (fun z => (localOut B s z).card) hs
  refine ⟨v,hv,?_⟩
  intro x hx ex
  have hsub : localOut B s x ⊆ localOut B s v := by
    intro y hy
    obtain ⟨hy',ey⟩ := mem_localOut.mp hy
    have ne : v ≠ y := fun he => ho ex (he ▸ ey)
    have ev : B v y := (hc v hv y hy' ne).resolve_right (fun e => ht ⟨v,x,y,ex,ey,e⟩)
    exact mem_localOut.mpr ⟨hy',ev⟩
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨x,mem_localOut.mpr ⟨hx,ex⟩,fun he => ho.loopless x (mem_localOut.mp he).2⟩)
  exact (not_lt_of_ge (hm x hx)) hlt

end IndTwo

end Chc
