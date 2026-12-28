import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpBlowup
import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpWinding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Deleting steps internal to a fiber projects each walk to a shorter
outer walk, except when the whole walk lies inside a single fiber. -/

namespace Sharp

variable {U V : Type} {A : U → U → Prop} {B : V → V → Prop}
variable {p q : U × V} {k r : ℕ}

theorem project (h : Moser.Joined (blowup A B) p q k) :
    (p.1 = q.1 ∧ Moser.Joined B p.2 q.2 k) ∨
      ∃ j, 0 < j ∧ j ≤ k ∧ Moser.Joined A p.1 q.1 j := by
  induction k generalizing q with
  | zero =>
    obtain rfl := Moser.joined_zero.mp h
    exact Or.inl ⟨rfl, Moser.joined_zero.mpr rfl⟩
  | succ k ih =>
    obtain ⟨s, hs, he⟩ := Moser.joined_succ.mp h
    rcases ih hs with ⟨h1, h2⟩ | ⟨j, hp, hj, ho⟩
    · rcases he with ha | ⟨heq, hb⟩
      · exact Or.inr ⟨1, by decide, Nat.succ_pos _, arc_joined (h1.symm ▸ ha)⟩
      · exact Or.inl ⟨h1.trans heq, h2.snoc hb⟩
    · rcases he with ha | ⟨heq, _⟩
      · exact Or.inr ⟨j + 1, Nat.succ_pos _, Nat.succ_le_succ hj, ho.snoc ha⟩
      · exact Or.inr ⟨j, hp, Nat.le_succ_of_le hj, heq ▸ ho⟩

theorem short_of_blowup (h : Short (blowup A B) r) : Short A r ∨ Short B r := by
  obtain ⟨k, hk, hr, f, hf, ha⟩ := h
  have hw : Moser.Joined (blowup A B) (f 0) (f 0) k := ⟨f, rfl, hf, ha⟩
  rcases project hw with ⟨_, g, h0, hg, hb⟩ | ⟨j, hj, hjk, g, h0, hg, hb⟩
  · exact Or.inr ⟨k, hk, hr, g, hg.trans h0.symm, hb⟩
  · exact Or.inl ⟨j, hj, hjk.trans hr, g, hg.trans h0.symm, hb⟩

theorem blowup_short_iff [Nonempty U] [Nonempty V] :
    Short (blowup A B) r ↔ Short A r ∨ Short B r := by
  refine ⟨short_of_blowup, ?_⟩
  rintro (⟨k, hp, hk, f, hf, ha⟩ | ⟨k, hp, hk, f, hf, ha⟩)
  · refine ⟨k, hp, hk, fun i => (f i, Classical.arbitrary V), ?_, fun i hi => Or.inl (ha i hi)⟩
    simp only [hf]
  · refine ⟨k, hp, hk, fun i => (Classical.arbitrary U, f i), ?_,
      fun i hi => Or.inr ⟨rfl, ha i hi⟩⟩
    simp only [hf]

theorem no_short_blowup (ha : ¬ Short A r) (hb : ¬ Short B r) :
    ¬ Short (blowup A B) r := fun h => (short_of_blowup h).elim ha hb

theorem triangle_short (h : Triangle A) : Short A 3 := by
  obtain ⟨x, y, z, hxy, hyz, hzx⟩ := h
  obtain ⟨f, h0, hf, ha⟩ := ((arc_joined hxy).snoc hyz).snoc hzx
  exact ⟨3, by decide, le_rfl, f, hf.trans h0.symm, ha⟩

end Sharp

end Chc
