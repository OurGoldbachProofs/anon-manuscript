import MalleConjectureAndStackyTamagawaSystems.MstPermDetection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*} [Fintype α]

/-- Both attainment and the universal bound are required. -/
structure IsPermMinimum (A : Subgroup (Equiv.Perm α)) (d : ℕ) : Prop where
  attained : ∃ g ∈ A, g ≠ 1 ∧ permIndex g = d
  lower : ∀ g ∈ A, g ≠ 1 → d ≤ permIndex g

noncomputable def leastPermIndex (A : Subgroup (Equiv.Perm α)) : ℕ :=
  sInf {d | ∃ g ∈ A, g ≠ 1 ∧ permIndex g = d}

/-- The reciprocal of the least positive index for a group with a
nonidentity element. -/
noncomputable def permExponent (A : Subgroup (Equiv.Perm α)) : ℚ :=
  (leastPermIndex A : ℚ)⁻¹

variable {A : Subgroup (Equiv.Perm α)} {d : ℕ}

theorem leastPermIndex_spec (hA : ∃ g ∈ A, g ≠ 1) : IsPermMinimum A (leastPermIndex A) := by
  obtain ⟨g, hg, hn⟩ := hA
  constructor
  · exact Nat.sInf_mem (s := {i | ∃ u ∈ A, u ≠ 1 ∧ permIndex u = i})
      ⟨permIndex g, g, hg, hn, rfl⟩
  · exact fun u hu hun => Nat.sInf_le (s := {i | ∃ v ∈ A, v ≠ 1 ∧ permIndex v = i})
      ⟨u, hu, hun, rfl⟩

theorem IsPermMinimum.unique {e : ℕ} (hd : IsPermMinimum A d) (he : IsPermMinimum A e) :
    d = e := by
  obtain ⟨g, hg, hn, rfl⟩ := hd.attained
  obtain ⟨u, hu, hun, rfl⟩ := he.attained
  exact Nat.le_antisymm (hd.lower u hu hun) (he.lower g hg hn)

theorem IsPermMinimum.least (hd : IsPermMinimum A d) : leastPermIndex A = d := by
  obtain ⟨g, hg, hn, _⟩ := hd.attained
  exact (leastPermIndex_spec ⟨g, hg, hn⟩).unique hd

theorem IsPermMinimum.exponent (hd : IsPermMinimum A d) : permExponent A = (d : ℚ)⁻¹ := by
  rw [permExponent, hd.least]

theorem IsPermMinimum.pos (hd : IsPermMinimum A d) : 0 < d := by
  obtain ⟨g, _, hn, rfl⟩ := hd.attained
  exact permIndex_pos hn

theorem IsPermMinimum.lt_card [Nonempty α] (hd : IsPermMinimum A d) :
    d < Fintype.card α := by
  obtain ⟨g, _, _, rfl⟩ := hd.attained
  exact permIndex_lt_card g

end MalleConjectureAndStackyTamagawaSystems
