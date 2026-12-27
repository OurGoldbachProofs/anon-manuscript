import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceAdelic
import TranscendentalK3AndEtaleBrauerObstructions.TkeWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


def Failure (M : ℕ) : Prop :=
  Soluble (M:ℝ) ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Soluble (M:ℚ_[p])) ∧ ¬ Soluble (M:ℚ)

theorem odd_family {L : List ℕ} (f : Factors L) (nd : L.Nodup) (od : Odd L.length) :
    Failure L.prod ∧ (∃ s, AdelicSigns L.prod s) ∧ ¬ Orthogonal L := by
  refine ⟨⟨real_place _,padic_place f,obstruction f nd od⟩,⟨_,adelic f nd⟩,?_⟩
  rw [orthogonal_iff f nd]
  exact Nat.not_even_iff_odd.mpr od

theorem window {k X H : ℕ} (od : Odd k) (room : Window.Room k X H)
    (h : Window.Endpoints 5 X H) :
    ∃ L : List ℕ, L.length = k ∧ L.Nodup ∧ Factors L ∧
      (∀ p ∈ L, X < p ∧ p ≤ X+H) ∧ Failure L.prod ∧
      (∃ s, AdelicSigns L.prod s) ∧ ¬ Orthogonal L := by
  obtain ⟨L,hl,nd,w⟩ := Window.select_five room h
  have f : Factors L := fun p hp => ⟨(w p hp).1,(w p hp).2.1⟩
  exact ⟨L,hl,nd,f,fun p hp => (w p hp).2.2,odd_family f nd (hl.symm ▸ od)⟩

theorem five : Failure 5 ∧ ¬ Orthogonal [5] := by
  have f : Factors [5] := by simp [Factors]; decide +kernel
  have t := odd_family f (by decide) (by exact ⟨0,rfl⟩)
  exact ⟨t.1,t.2.2⟩

theorem triple : Failure (5*13*29) ∧ ¬ Orthogonal [5,13,29] := by
  have f : Factors [5,13,29] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  have t := odd_family f (by decide) ⟨1,rfl⟩
  exact ⟨t.1,t.2.2⟩

theorem quintuple : Failure (5*13*29*37*53) ∧ ¬ Orthogonal [5,13,29,37,53] := by
  have f : Factors [5,13,29,37,53] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have t := odd_family f (by decide) ⟨2,rfl⟩
  exact ⟨t.1,t.2.2⟩

theorem even_pair : Soluble (65:ℚ) ∧ Orthogonal [5,13] := by
  have f : Factors [5,13] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide +kernel
  exact ⟨⟨-7,8,3,1,0,companion⟩,(orthogonal_iff f (by decide)).mpr ⟨1,rfl⟩⟩

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
