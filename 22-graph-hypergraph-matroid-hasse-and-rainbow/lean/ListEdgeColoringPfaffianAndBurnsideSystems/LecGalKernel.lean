import ListEdgeColoringPfaffianAndBurnsideSystems.LecGame

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

/-! A kernel lemma for the online game. The directed relation may contain
both arcs on a pair, which is needed for parallel edges in the application. -/

variable {V : Type} {G D : V → V → Prop}
    {s m t : Finset V} {f : V → ℕ}

def OrientationOn (G D : V → V → Prop) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, G x y ↔ D x y ∨ D y x

def Kernel (G D : V → V → Prop) (m t : Finset V) : Prop :=
  t ⊆ m ∧ Independent G t ∧ ∀ x ∈ m, x ∉ t → ∃ y ∈ t, D x y

def KernelPerfectOn (G D : V → V → Prop) (s : Finset V) : Prop :=
  ∀ m ⊆ s, ∃ t, Kernel G D m t

noncomputable def out (D : V → V → Prop) (s : Finset V) (x : V) : Finset V := by
  classical
  exact s.filter (D x)

@[simp] theorem mem_out {x y : V} : y ∈ out D s x ↔ y ∈ s ∧ D x y := by
  classical
  exact Finset.mem_filter

theorem Kernel.nonempty (hk : Kernel G D m t) (hm : m.Nonempty) : t.Nonempty := by
  obtain ⟨x, hx⟩ := hm
  by_cases h : x ∈ t
  · exact ⟨x, h⟩
  obtain ⟨y, hy, _⟩ := hk.2.2 x hx h
  exact ⟨y, hy⟩

theorem KernelPerfectOn.mono (hp : KernelPerfectOn G D s) (h : m ⊆ s) :
    KernelPerfectOn G D m :=
  fun a ha => hp a (ha.trans h)

theorem out_mono (D : V → V → Prop) (x : V) (h : m ⊆ s) : out D m x ⊆ out D s x :=
  fun _ hy => mem_out.mpr ⟨h (mem_out.mp hy).1, (mem_out.mp hy).2⟩

variable [DecidableEq V]

theorem Kernel.drop (hk : Kernel G D m t) (hms : m ⊆ s)
    {x : V} (hx : x ∈ m) (hxt : x ∉ t) :
    (out D (s \ t) x).card < (out D s x).card := by
  obtain ⟨y, hy, hxy⟩ := hk.2.2 x hx hxt
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (out_mono D x Finset.sdiff_subset)).mpr
  exact ⟨y, mem_out.mpr ⟨hms (hk.1 hy), hxy⟩,
    fun h => (Finset.mem_sdiff.mp (mem_out.mp h).1).2 hy⟩

theorem Kernel.budget (hk : Kernel G D m t) (hms : m ⊆ s)
    (hf : ∀ x ∈ s, (out D s x).card < f x) :
    ∀ x ∈ s \ t, (out D (s \ t) x).card < debit f m x := by
  intro x hx
  obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hx
  have bound := hf x hs
  by_cases hm : x ∈ m
  · have hd := hk.drop hms hm ht
    rw [debit, ite_eq_left hm]
    omega
  rw [debit, ite_eq_right hm]
  exact lt_of_le_of_lt (Finset.card_le_card (out_mono D x Finset.sdiff_subset)) bound

theorem kernel_win (hp : KernelPerfectOn G D s)
    (hf : ∀ x ∈ s, (out D s x).card < f x) : Win G s f := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    apply Win.intro
    · exact fun x hx => Nat.lt_of_le_of_lt (Nat.zero_le _) (hf x hx)
    intro m hms hm
    obtain ⟨t, hk⟩ := hp m hms
    have hs := Finset.sdiff_ssubset (hk.1.trans hms) (hk.nonempty hm)
    exact ⟨t, hk.1, hk.2.1, ih _ hs (hp.mono Finset.sdiff_subset) (hk.budget hms hf)⟩

theorem kernel_paintable [Fintype V] (hp : KernelPerfectOn G D Finset.univ)
    (hf : ∀ x, (out D Finset.univ x).card < f x) : Paintable G f :=
  kernel_win hp (fun x _ => hf x)


end Lec.Galvin
