import CaccettaHaggkvistFlagAlgebraSystems.ChcLadder
import CaccettaHaggkvistFlagAlgebraSystems.ChcAmplify

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type}

section
variable [Fintype V] {A : V → V → Prop} {d : ℕ}

theorem homogeneous_subgraph (hd : MinOut A d) :
    ∃ B : V → V → Prop, (∀ x y, B x y → A x y) ∧ Regular B d := by
  obtain ⟨B,hb,hu⟩ := Shen.trim (A := A) (s := Finset.univ) (d := d) (fun x _ => hd x)
  exact ⟨B,hb,fun x => hu x (Finset.mem_univ _)⟩

def edgeMinimal (A : V → V → Prop) (d : ℕ) : Prop :=
  MinOut A d ∧ ∀ B : V → V → Prop, (∀ x y, B x y → A x y) → MinOut B d → A = B

theorem edgeMinimal_iff : edgeMinimal A d ↔ Regular A d := by
  constructor
  · rintro ⟨hd,hm⟩
    obtain ⟨B,hb,hr⟩ := homogeneous_subgraph hd
    rw [hm B hb (fun x => (hr x).ge)]
    exact hr
  · intro hr
    refine ⟨fun x => (hr x).ge,?_⟩
    intro B hb hd
    funext x y
    have h : out B x ⊆ out A x := fun z hz => mem_out.mpr (hb _ _ (mem_out.mp hz))
    have he := Finset.eq_of_subset_of_card_le h ((hr x).le.trans (hd x))
    rw [← mem_out (A := A), ← mem_out (A := B), he]

end

theorem deletion_low {A : V → V → Prop} {s : Finset V} {c : ℝ} (hs : Shen.ThinBelow A s c)
    {v : V} [DecidableEq V] (hv : v ∈ s) (hn : 1 < s.card) :
    ∃ x ∈ s, x ≠ v ∧ ((localOut A (s.erase v) x).card : ℝ) < c * (s.card - 1 : ℕ) := by
  have h := Finset.card_erase_of_mem hv
  obtain ⟨x,hx,hd⟩ := hs _ (Finset.erase_ssubset hv) (Finset.card_pos.mp (by omega))
  rw [h] at hd
  exact ⟨x,(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hx).1,hd⟩

variable [Fintype V] [Nonempty V] {A : V → V → Prop}

theorem small_by_residue (hd : Fintype.card V ≤ 3 * delta A)
    (hn : Fintype.card V ≤ 38 ∨
      Fintype.card V % 3 = 1 ∧ Fintype.card V ≤ 109 ∨
      Fintype.card V % 3 = 2 ∧ Fintype.card V ≤ 74) : Short A 3 :=
  digraph_short (by omega)

end Chc
