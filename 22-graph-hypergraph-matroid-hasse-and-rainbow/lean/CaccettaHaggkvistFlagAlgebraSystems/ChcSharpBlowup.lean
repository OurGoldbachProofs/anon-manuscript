import CaccettaHaggkvistFlagAlgebraSystems.ChcTransAutomorphism
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Balanced substitution. Each vertex of A is replaced by a copy of B.
Each arc of A becomes the complete directed cut between the copies. -/

namespace Sharp

variable {U V : Type}

def blowup (A : U → U → Prop) (B : V → V → Prop) (p q : U × V) : Prop :=
  A p.1 q.1 ∨ (p.1 = q.1 ∧ B p.2 q.2)

variable {A : U → U → Prop} {B : V → V → Prop}

theorem blowup_loopless (ha : Loopless A) (hb : Loopless B) :
    Loopless (blowup A B) := by
  rintro ⟨x, y⟩ (h | h)
  · exact ha x h
  · exact hb y h.2

theorem blowup_oriented (ha : Oriented A) (hb : Oriented B) :
    Oriented (blowup A B) := by
  intro p q hp hq
  rcases hp with h | ⟨he, h⟩ <;> rcases hq with h' | ⟨he', h'⟩
  · exact ha h h'
  · exact ha.loopless _ (he' ▸ h)
  · exact ha.loopless _ (he ▸ h')
  · exact hb h h'

theorem blowup_transitive (ha : VertexTransitive A) (hb : VertexTransitive B) :
    VertexTransitive (blowup A B) := by
  rintro ⟨u, v⟩ ⟨x, y⟩
  obtain ⟨a, rfl, ha'⟩ := ha u x
  obtain ⟨b, rfl, hb'⟩ := hb v y
  refine ⟨a.prodCongr b, rfl, ?_⟩
  rintro ⟨p, q⟩ ⟨s, t⟩
  change (A (a p) (a s) ∨ (a p = a s ∧ B (b q) (b t))) ↔
    (A p s ∨ (p = s ∧ B q t))
  rw [ha', hb', a.injective.eq_iff]

variable [Fintype U] [Fintype V]

theorem blowup_degree (ha : Loopless A) (B : V → V → Prop) (p : U × V) :
    (out (blowup A B) p).card =
      (out A p.1).card * Fintype.card V + (out B p.2).card := by
  classical
  have he : out (blowup A B) p =
      (out A p.1 ×ˢ Finset.univ) ∪ ({p.1} ×ˢ out B p.2) := by
    ext q
    rw [mem_out, blowup, Finset.mem_union, Finset.mem_product, Finset.mem_product,
      mem_out, mem_out, Finset.mem_singleton, eq_comm (a := q.1), and_iff_left (Finset.mem_univ _)]
  have hd : Disjoint (out A p.1 ×ˢ (Finset.univ : Finset V))
      ({p.1} ×ˢ out B p.2) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hx hy
    have h := mem_out.mp (Finset.mem_product.mp hx).1
    rw [Finset.mem_singleton.mp (Finset.mem_product.mp hy).1] at h
    exact ha _ h
  rw [he, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
    Finset.card_univ, Finset.card_singleton, one_mul]

theorem blowup_regular {d e : ℕ} (hl : Loopless A) (ha : Regular A d) (hb : Regular B e) :
    Regular (blowup A B) (d * Fintype.card V + e) := by
  intro p
  rw [blowup_degree hl, ha p.1, hb p.2]

theorem blowup_delta [Nonempty U] [Nonempty V] (hl : Loopless A) (B : V → V → Prop) :
    delta (blowup A B) = delta A * Fintype.card V + delta B := by
  apply Nat.le_antisymm
  · obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ
      (fun x => (out A x).card) Finset.univ_nonempty
    obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ
      (fun y => (out B y).card) Finset.univ_nonempty
    have hu := minOut_delta (blowup A B) (x,y)
    rw [blowup_degree hl] at hu
    exact hu.trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ ((minOut_iff A).mp fun z => hx z (Finset.mem_univ _)))
      ((minOut_iff B).mp fun z => hy z (Finset.mem_univ _)))
  · rw [← minOut_iff]
    intro p
    rw [blowup_degree hl]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (minOut_delta A _)) (minOut_delta B _)

end Sharp

end Chc
