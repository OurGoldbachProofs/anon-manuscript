import TuzaTriangleTransversal.TttRainbow
import TuzaTriangleTransversal.TttPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {X I E : Type} [DecidableEq X] [DecidableEq I] [DecidableEq E]

def padded (f : X → I) (d : ℕ) : X ⊕ I × Fin d → I := Sum.elim f Prod.fst

def ticket (r : X → Finset E) (d : ℕ) : X ⊕ I × Fin d → Finset (E ⊕ Fin d) :=
  Sum.elim (fun x => (r x).disjSum ∅) (fun p => {Sum.inr p.2})

def enabled (T : Finset X) (d : ℕ) : X ⊕ I × Fin d → Prop :=
  Sum.elim (· ∈ T) (fun _ => True)

variable {T L : Finset X} {f : X → I} {r : X → Finset E} {U : Finset I} {d k m : ℕ}

omit [DecidableEq X] [DecidableEq I] [DecidableEq E] in
theorem ticket_left (x y : X) :
    Disjoint (ticket (I := I) r d (.inl x)) (ticket (I := I) r d (.inl y)) ↔ Disjoint (r x) (r y) := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h e he he'
    exact h (a := .inl e) (Finset.inl_mem_disjSum.mpr he) (Finset.inl_mem_disjSum.mpr he')
  · intro h e he he'
    cases e with
    | inl e => exact h (Finset.inl_mem_disjSum.mp he) (Finset.inl_mem_disjSum.mp he')
    | inr e => simp [ticket] at he

omit [DecidableEq X] [DecidableEq I] [DecidableEq E] in
theorem ticket_cross (x : X) (p : I × Fin d) :
    Disjoint (ticket (I := I) r d (.inl x)) (ticket r d (.inr p)) := by
  simp [ticket]

omit [DecidableEq X] [DecidableEq I] [DecidableEq E] in
theorem ticket_right (p q : I × Fin d) (h : p.2 ≠ q.2) :
    Disjoint (ticket r d (.inr p)) (ticket r d (.inr q)) := by
  simp [ticket,h]

omit [DecidableEq X] [DecidableEq I] [DecidableEq E] in
theorem project_real {s : Finset (X ⊕ I × Fin d)}
    (hs : Simplex (Palette (enabled T d) (padded f d) U) (ticket r d) s) :
    Simplex (Palette (· ∈ T) f U) r s.toLeft ∧ s.toRight.card ≤ d := by
  refine ⟨⟨fun x hx => hs.1 (.inl x) (Finset.mem_toLeft.mp hx),?_⟩,?_⟩
  · intro x hx y hy hn
    exact (ticket_left x y).mp (hs.2 (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      (fun e => hn (Sum.inl.inj e)))
  · have inj : Set.InjOn Prod.snd (s.toRight : Set (I × Fin d)) := by
      intro x hx y hy he
      by_contra ne
      have hd := hs.2 (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
        (fun e => ne (Sum.inr.inj e))
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self (Sum.inr x.2))
        (Finset.mem_singleton.mpr (congrArg Sum.inr he))
    simpa using Finset.card_le_card_of_injOn Prod.snd
      (s := s.toRight) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) inj

omit [DecidableEq X] [DecidableEq I] in
theorem available_real (hl : (L : Set X).PairwiseDisjoint r) (s : Finset X)
    (hk : ∀ x ∈ s, (r x).card ≤ k) (hn : s.card * k < L.card) :
    ∃ x ∈ L, ∀ y ∈ s, Disjoint (r x) (r y) := by
  classical
  by_contra! h
  have hh : ∀ x ∈ L, ∃ e, e ∈ r x ∧ e ∈ s.biUnion r := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x hx
    obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp hxy
    exact ⟨e,he,Finset.mem_biUnion.mpr ⟨y,hy,he'⟩⟩
  have : Nonempty E := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hn)
    exact ⟨(hh _ hx).choose⟩
  choose! a ha hb using hh
  have hc : L.card ≤ (s.biUnion r).card := by
    refine Finset.card_le_card_of_injOn a (fun x hx => hb x hx) ?_
    intro x hx y hy eq
    exact hl.elim hx hy (Finset.not_disjoint_iff.mpr ⟨_,ha _ hx,eq.symm ▸ ha _ hy⟩)
  exact hn.not_ge (hc.trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul _ _ _ hk)))

omit [DecidableEq X] [DecidableEq I] in
theorem padded_pool (hn : U.Nonempty) (hl : Simplex (Palette (· ∈ T) f U) r L)
    (hk : ∀ x ∈ T, (r x).card ≤ k) (hm : (U.card - 1 - d) * k < L.card ∨ U.card ≤ d) :
    ∃ M, Reservoir (Palette (enabled T d) (padded f d) U) (ticket r d) (U.card - 1) M := by
  obtain ⟨i,hi⟩ := hn
  let M : X ⊕ I × Fin d → Prop := Sum.elim (· ∈ L) (fun p => p.1 = i)
  refine ⟨M,?_,?_,?_⟩
  · rintro (x|p) h
    · exact hl.1 x h
    · exact ⟨trivial,show p.1 ∈ U by rw [show p.1 = i from h]; exact hi⟩
  · rintro (x|p) hx (y|q) hy ne
    · exact (ticket_left ..).mpr (hl.2 hx hy (fun e => ne (congrArg Sum.inl e)))
    · exact ticket_cross x q
    · exact (ticket_cross y p).symm
    · exact ticket_right p q (fun e => ne (congrArg Sum.inr
        (Prod.ext ((show p.1 = i from hx).trans (show q.1 = i from hy).symm) e)))
  · intro s hs hsize
    by_cases h : s.toRight.card < d
    · obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := s.toRight.image Prod.snd) (t := Finset.univ)
        (by rw [Finset.card_univ,Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_image_le h)
      refine ⟨.inr (i,j),rfl,?_⟩
      rintro (x|p) hp _
      · exact (ticket_cross ..).symm
      · exact ticket_right _ _ (fun e => hj (Finset.mem_image.mpr
          ⟨p,Finset.mem_toRight.mpr hp,e.symm⟩))
    · have hcount := Finset.card_toLeft_add_card_toRight (u := s)
      have hp := Finset.card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
      have hc : s.toLeft.card * k < L.card := (Nat.mul_le_mul_right k
        (show s.toLeft.card ≤ U.card - 1 - d by omega)).trans_lt (by omega)
      obtain ⟨x,hx,hd⟩ := available_real hl.2 s.toLeft
        (fun z hz => hk z (((project_real hs).1.1 z hz).1)) hc
      refine ⟨.inl x,hx,?_⟩
      rintro (y|p) hy _
      · exact (ticket_left ..).mpr (hd y (Finset.mem_toLeft.mpr hy))
      · exact ticket_cross ..

theorem deficient_palette (T : Finset X) (f : X → I) (r : X → Finset E)
    (hk : ∀ x ∈ T, (r x).card ≤ k)
    (hm : ∀ s, Simplex (· ∈ T) r s → Set.InjOn f (↑s : Set X) → s.card ≤ m) :
    ∃ U ⊆ T.image f, ∀ L, Simplex (Palette (· ∈ T) f U) r L →
      L.card + ((T.image f).card - U.card) * k ≤ m * k := by
  classical
  let C := T.image f
  by_cases hc : C.card ≤ m
  · refine ⟨∅,Finset.empty_subset _,fun L hl => ?_⟩
    have h : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Finset.notMem_empty _ (hl.1 x hx).2
    simpa [h] using Nat.mul_le_mul_right k hc
  by_contra! bad
  let d := C.card - m - 1
  have hall : ∀ S ⊆ C, S.Nonempty →
      ∃ M, Reservoir (Palette (enabled T d) (padded f d) S) (ticket r d) (S.card - 1) M := by
    intro S hs hn
    obtain ⟨L,hL,hc'⟩ := bad S hs
    apply padded_pool hn hL hk
    by_cases he : S.card ≤ d
    · exact .inr he
    left
    have hle := Finset.card_le_card hs
    have heq : m = (S.card - 1 - d) + (C.card - S.card) := by unfold d at *; omega
    change m * k < L.card + (C.card - S.card) * k at hc'
    rw [heq,add_mul] at hc'
    omega
  obtain ⟨s,hs,he,hi⟩ := colorful_matching C hall
  obtain ⟨hl,hd⟩ := project_real hs
  have hle := hm s.toLeft ⟨fun x hx => (hl.1 x hx).1,hl.2⟩ (by
    intro x hx y hy e
    exact Sum.inl.inj (hi (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy) e))
  have := Finset.card_toLeft_add_card_toRight (u := s)
  unfold d at hd
  omega

end TuzaTriangleTransversal
