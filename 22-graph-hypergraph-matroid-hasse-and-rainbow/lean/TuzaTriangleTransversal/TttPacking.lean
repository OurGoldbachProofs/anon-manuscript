import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E : Type} [DecidableEq E]

abbrev Family (E : Type) := Finset (Finset E)

def supp (P : Family E) := P.biUnion id

def Packs (P : Family E) : Prop := (P : Set (Finset E)).PairwiseDisjoint id

def Hits (C : Finset E) (F : Family E) : Prop :=
  ∀ t ∈ F, ¬ Disjoint t C

def Proper (F : Family E) : Prop := ∀ t ∈ F, t.Nonempty

def rest (F : Family E) (C : Finset E) : Family E := F.filter (Disjoint · C)

noncomputable def choices (F : Family E) : Finset (Family E) := by
  classical
  exact F.powerset.filter Packs

noncomputable def nu (F : Family E) : ℕ := (choices F).sup Finset.card

noncomputable def tau (F : Family E) : ℕ := by
  classical
  exact if h : ∃ n, ∃ C, Hits C F ∧ C.card = n then Nat.find h else 0

variable {P Q F H : Family E} {C D : Finset E} {e : E}

theorem mem_supp : e ∈ supp P ↔ ∃ t ∈ P, e ∈ t := Finset.mem_biUnion

theorem part_supp (h : C ∈ P) : C ⊆ supp P :=
  fun _ he => mem_supp.mpr ⟨C, h, he⟩

theorem supp_mono (h : P ⊆ F) : supp P ⊆ supp F := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_supp.mp hx
  exact part_supp (h ht) hxt

theorem supp_union (P Q : Family E) : supp (P ∪ Q) = supp P ∪ supp Q := by
  ext
  simp only [mem_supp, Finset.mem_union]
  aesop

theorem supp_insert (C : Finset E) (P : Family E) :
    supp (insert C P) = C ∪ supp P := by simp [supp]

omit [DecidableEq E] in
theorem Packs.sub (hp : Packs P) (h : Q ⊆ P) : Packs Q :=
  fun _ hi _ hj => hp (h hi) (h hj)

theorem Packs.join (hp : Packs P) (hq : Packs Q) (h : Disjoint (supp P) (supp Q)) :
    Packs (P ∪ Q) := by
  intro i hi j hj hn
  change Disjoint i j
  rcases Finset.mem_union.mp hi with a|a <;> rcases Finset.mem_union.mp hj with b|b
  · exact hp a b hn
  · exact h.mono (part_supp a) (part_supp b)
  · exact h.symm.mono (part_supp a) (part_supp b)
  · exact hq a b hn

theorem Packs.add (hp : Packs P) (h : Disjoint C (supp P)) : Packs (insert C P) := by
  simpa using (show Packs {C} from by simp [Packs]).join hp (by simpa [supp] using h)

theorem proper_disjoint (hf : Proper P) (h : Disjoint (supp P) (supp Q)) :
    Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun t ht hu => ?_
  obtain ⟨x,hx⟩ := hf t ht
  exact Finset.disjoint_left.mp h (part_supp ht hx) (part_supp hu hx)

omit [DecidableEq E] in
theorem mem_choices : P ∈ choices F ↔ P ⊆ F ∧ Packs P := by
  classical
  simp [choices]

omit [DecidableEq E] in
theorem pack_le (h : P ⊆ F) (hp : Packs P) : P.card ≤ nu F :=
  Finset.le_sup (f := Finset.card) (mem_choices.mpr ⟨h,hp⟩)

omit [DecidableEq E] in
theorem maximum (F : Family E) : ∃ P ⊆ F, Packs P ∧ P.card = nu F := by
  obtain ⟨P,hP,eP⟩ := Finset.exists_mem_eq_sup (choices F)
    ⟨∅, mem_choices.mpr ⟨Finset.empty_subset _, by simp [Packs]⟩⟩ Finset.card
  exact ⟨P, (mem_choices.mp hP).1, (mem_choices.mp hP).2, eP.symm⟩

omit [DecidableEq E] in
theorem Proper.sub (hf : Proper F) (h : H ⊆ F) : Proper H := fun t ht => hf t (h ht)

theorem Proper.self (hf : Proper F) : Hits (supp F) F := by
  intro t ht h
  obtain ⟨x,hx⟩ := hf t ht
  exact Finset.disjoint_left.mp h hx (part_supp ht hx)

omit [DecidableEq E] in
theorem cover_le (h : Hits C F) : tau F ≤ C.card := by
  classical
  have hex : ∃ n, ∃ D, Hits D F ∧ D.card = n := ⟨_,C,h,rfl⟩
  unfold tau
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨C,h,rfl⟩

omit [DecidableEq E] in
theorem minimum (hf : Proper F) : ∃ C, Hits C F ∧ C.card = tau F := by
  classical
  have hex : ∃ n, ∃ C, Hits C F ∧ C.card = n := ⟨_,_,hf.self,rfl⟩
  unfold tau
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

theorem maximum_hits (hf : Proper F) (hs : P ⊆ F) (hp : Packs P)
    (hc : P.card = nu F) : Hits (supp P) F := by
  intro t ht hd
  have hn : t ∉ P := fun h => (hf.sub hs).self t h hd
  have := pack_le (Finset.insert_subset ht hs) (hp.add hd)
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem mem_rest : C ∈ rest F D ↔ C ∈ F ∧ Disjoint C D := Finset.mem_filter

theorem rest_sub (F : Family E) (C : Finset E) : rest F C ⊆ F :=
  Finset.filter_subset _ _

theorem rest_disj (h : Q ⊆ rest F C) : Disjoint C (supp Q) :=
  (Finset.disjoint_biUnion_right ..).mpr fun _ ht => (mem_rest.mp (h ht)).2.symm

theorem cut_le (hf : Proper F) (C : Finset E) : tau F ≤ C.card + tau (rest F C) := by
  obtain ⟨D,hD,eD⟩ := minimum (hf.sub (rest_sub F C))
  have h : Hits (C ∪ D) F := by
    intro t ht hd
    exact hD t (mem_rest.mpr ⟨ht,hd.mono_right Finset.subset_union_left⟩)
      (hd.mono_right Finset.subset_union_right)
  exact (cover_le h).trans ((Finset.card_union_le ..).trans_eq (by rw [eD]))

theorem add_le (hf : Proper F) (hs : P ⊆ F) (hp : Packs P)
    (hq : Q ⊆ rest F (supp P)) (h : Packs Q) : P.card + Q.card ≤ nu F := by
  have hd := rest_disj hq
  rw [← Finset.card_union_of_disjoint (proper_disjoint (hf.sub hs) hd)]
  exact pack_le (Finset.union_subset hs (hq.trans (rest_sub ..))) (hp.join h hd)

theorem delete_le (hf : Proper F) (ht : C ∈ F) : nu (rest F C) + 1 ≤ nu F := by
  obtain ⟨Q,hq,h,e⟩ := maximum (rest F C)
  have h' : {C} ⊆ F := Finset.singleton_subset_iff.mpr ht
  have := add_le hf h' (by simp [Packs]) (Q := Q) (by simpa [supp] using hq) h
  simpa [e,Nat.add_comm] using this

omit [DecidableEq E] in
theorem nu_le_tau (hf : Proper F) : nu F ≤ tau F := by
  obtain ⟨P,hs,hp,ep⟩ := maximum F
  obtain ⟨C,hc,ec⟩ := minimum hf
  have H : ∀ t ∈ P, ∃ e, e ∈ t ∧ e ∈ C :=
    fun t ht => Finset.not_disjoint_iff.mp (hc t (hs ht))
  rcases P.eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [← ep,h]
  have : Nonempty E := ⟨(H u hu).choose⟩
  choose! f h1 h2 using H
  rw [← ep, ← ec]
  refine Finset.card_le_card_of_injOn f (fun _ ht => h2 _ ht) ?_
  intro s hs' t ht he
  exact Set.PairwiseDisjoint.elim hp hs' ht
    (Finset.not_disjoint_iff.mpr ⟨f s,h1 s hs',he.symm ▸ h1 t ht⟩)

end TuzaTriangleTransversal
