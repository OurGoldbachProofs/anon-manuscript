module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- Exact cardinality and characterization of all surviving CRT classes.
The implication from a failed equation is one-way. -/
def Counted (k h m C : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ n, P n → n % h = 1) ∧
  (∀ n, 0 < n → n % h = 1 → ¬ Sol k n → P n) ∧
  ∃ S : Finset (ZMod m), S.card = C ∧ ∀ n : ℕ, (n : ZMod m) ∈ S ↔ P n

variable {k h m C q : ℕ} {P : ℕ → Prop} {F : List ℕ}

theorem startCount (k h : ℕ) (hh : 1 < h) :
    Counted k h h 1 (fun n => n % h = 1) := by
  refine ⟨fun _ a => a,fun _ _ a _ => a,{1},Finset.card_singleton _,?_⟩
  intro n
  rw [Finset.mem_singleton,← Nat.cast_one (R:=ZMod h),ZMod.natCast_eq_natCast_iff]
  exact Iff.of_eq (by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hh])

theorem Counted.step [NeZero q] (p : Counted k h m C P)
    (co : m.Coprime q) (cert : FilterSound k h q F) {j : ℕ}
    (data : F.length = j ∧ F.Nodup ∧ F.all (fun i => i < q) = true) :
    Counted k h (m*q) (C*(q-j)) (fun n => P n ∧ n % q ∉ F) := by
  obtain ⟨base,sound,S,sz,mem⟩ := p
  refine ⟨fun n t => base n t.1,fun n hn a b => ⟨sound n hn a b,fun r => b (cert hn a r)⟩,
    join co S (keep q F),?_,?_⟩
  · rw [card_join,sz,card_keep F data.2.1 data.2.2,data.1]
  intro n
  rw [mem_join,mem,mem_keep]

end Ese
