module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G)

def orbitSet (i : Slot) : Set Slot := Set.range (fun g => A.p g i)

theorem orbit_shift (g : G) (i : Slot) : orbitSet A (A.p g i) = orbitSet A i := by
  ext j
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h*g, A.perm h g i⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h*g⁻¹, by simp only [A.perm, A.undo]⟩

noncomputable def reprSlot (s : Set Slot) (h : s.Nonempty) : Slot := Classical.choose h

noncomputable def base (i : Slot) : Slot := reprSlot (orbitSet A i) ⟨_,1,rfl⟩

theorem base_fixed (g : G) (i : Slot) : base A (A.p g i) = base A i := by
  unfold base
  congr 1
  exact orbit_shift A g i

theorem from_base (i : Slot) : ∃ g, A.p g (base A i) = i := by
  have h : (orbitSet A i).Nonempty := ⟨_,1,rfl⟩
  have q : base A i ∈ orbitSet A i := by
    exact Classical.choose_spec h
  obtain ⟨g,hg⟩ := q
  exact ⟨g⁻¹, by rw [← show A.p g i = base A i from hg, A.undo]⟩

noncomputable def path (i : Slot) := Classical.choose (from_base A i)

theorem path_spec (i : Slot) : A.p (path A i) (base A i) = i :=
  Classical.choose_spec (from_base A i)

end Qdp
