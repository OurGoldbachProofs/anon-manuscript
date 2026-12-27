module
public import ExpandersDiscrepancyAndTucker.EvtMass

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

variable {W : Type*} [DecidableEq W]

/-- Adjoining an isolated induced copy of a graph multiplies its polynomial. -/
theorem poly_copy (G : Net V) (H : Net W) (c : ℝ) (f : V → W) (hf : Function.Injective f)
    (edge : ∀ i j, f j ∈ H.adj (f i) ↔ j ∈ G.adj i)
    (B : Finset W) (hs : ∀ i, f i ∉ B) (hd : ∀ i, Disjoint B (H.adj (f i))) (S : Finset V) :
    poly H (fun _ => c) (B ∪ S.image f) = poly H (fun _ => c) B * poly G (fun _ => c) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · simp [he]
    let T := S.erase i
    have hti : i ∉ T := notMem_erase _ _
    have he : B ∪ S.image f = insert (f i) (B ∪ T.image f) := by
      rw [show S = insert i T from (insert_erase hi).symm, image_insert]
      ext; simp
    have hne : f i ∉ B ∪ T.image f := by
      simp [hs, hf.eq_iff, hti]
    have he' : (B ∪ T.image f) \ H.adj (f i) = B ∪ (T \ G.adj i).image f := by
      ext y
      have hh : y ∈ B → y ∉ H.adj (f i) := fun h => disjoint_left.1 (hd i) h
      simp only [mem_sdiff, mem_union, mem_image]
      constructor
      · rintro ⟨hy,hny⟩
        rcases hy with hy | ⟨j,hj,rfl⟩
        · exact Or.inl hy
        · exact Or.inr ⟨j,⟨hj, fun h => hny ((edge i j).2 h)⟩,rfl⟩
      rintro (hy | ⟨j,⟨hj,hj'⟩,rfl⟩)
      · exact ⟨Or.inl hy, hh hy⟩
      · exact ⟨Or.inr ⟨j,hj,rfl⟩, fun h => hj' ((edge i j).1 h)⟩
    rw [he, poly_insert H _ hne, he', ih T (erase_ssubset hi),
      ih _ (Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hi)),
      show S = insert i T from (insert_erase hi).symm, poly_insert G _ hti, erase_insert hti]
    ring

variable (d : ℕ) (G : Net V) (r : V)

def node (a : Fin d) (i : V) : Option (Fin d × V) := some (a,i)

def forkAdj : Option (Fin d × V) → Finset (Option (Fin d × V))
  | none => univ.image fun a => node d a r
  | some (a,i) => (G.adj i).image (node d a) ∪ if i = r then {none} else ∅

@[simp] theorem memFork_none (a : Fin d) (i : V) :
    some (a,i) ∈ forkAdj d G r none ↔ i = r := by simp [forkAdj, node, eq_comm]

@[simp] theorem none_memFork (a : Fin d) (i : V) :
    none ∈ forkAdj d G r (some (a,i)) ↔ i = r := by
  by_cases h : i = r <;> simp [forkAdj, node, h]

@[simp] theorem memFork_some (a b : Fin d) (i j : V) :
    some (a,i) ∈ forkAdj d G r (some (b,j)) ↔ a = b ∧ i ∈ G.adj j := by
  by_cases h : j = r <;> simp [forkAdj, node, h, eq_comm, and_comm]

def fork : Net (Option (Fin d × V)) where
  adj := forkAdj d G r
  symm := by
    rintro (_ | ⟨a,i⟩) (_ | ⟨b,j⟩)
    · exact id
    · simp
    · simp
    · simp only [memFork_some]
      exact fun h => ⟨h.1.symm,G.symm h.2⟩
  self := by
    rintro (_ | ⟨a,i⟩)
    · simp [forkAdj,node]
    · simp [G.self]

theorem fork_root : #((fork d G r).adj none) ≤ d := by
  change #(univ.image fun a => node d a r) ≤ d
  exact card_image_le.trans (by simp)

theorem fork_degree (hd : ∀ i, #(G.adj i) ≤ d+1) (hr : #(G.adj r) ≤ d) :
    ∀ j, #((fork d G r).adj j) ≤ d+1 := by
  rintro (_ | ⟨a,i⟩)
  · exact (fork_root d G r).trans (Nat.le_succ d)
  change #(forkAdj d G r (some (a,i))) ≤ d+1
  by_cases h : i = r
  · subst i
    rw [forkAdj, ite_eq_left rfl]
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans hr) (by simp))
  · rw [forkAdj, ite_eq_right h, union_empty]
    exact card_image_le.trans (hd _)

def forest (I : Finset (Fin d)) (S : Finset V) : Finset (Option (Fin d × V)) :=
  (I ×ˢ S).image some

@[simp] theorem forest_some (I : Finset (Fin d)) (S : Finset V) (a : Fin d) (i : V) :
    some (a,i) ∈ forest d I S ↔ a ∈ I ∧ i ∈ S := by simp [forest]

@[simp] theorem forest_none (I : Finset (Fin d)) (S : Finset V) :
    none ∉ forest d I S := by simp [forest]

theorem forest_poly (c : ℝ) (I : Finset (Fin d)) (S : Finset V) :
    poly (fork d G r) (fun _ => c) (forest d I S) = poly G (fun _ => c) S ^ #I := by
  induction I using Finset.induction_on with
  | empty => simp [forest]
  | @insert a I ha ih =>
    have he : forest d (insert a I) S = forest d I S ∪ S.image (node d a) := by
      ext x
      rcases x with _ | ⟨b,j⟩
      · simp [node]
      · simp [node, eq_comm]
        grind
    rw [he, poly_copy G _ c (node d a) (by intro i j; simp [node])
      (by intros; simp [node,fork]) _ (by intro; simp [node,ha]) (by
        intro i
        rw [disjoint_left]
        rintro (_ | ⟨b,j⟩)
        · simp
        · simp [node, fork]
          grind), ih, card_insert_of_notMem ha, pow_succ]

variable [Fintype V]

theorem fork_minus :
    (univ : Finset (Option (Fin d × V))).erase none = forest d univ univ := by
  ext x
  rcases x with _ | ⟨a,i⟩ <;> simp

theorem fork_clear :
    (forest d univ (univ : Finset V)) \ (fork d G r).adj none =
      forest d univ (univ.erase r) := by
  ext x
  rcases x with _ | ⟨a,i⟩ <;> simp [fork]

theorem fork_poly (c : ℝ) :
    poly (fork d G r) (fun _ => c) univ =
      poly G (fun _ => c) univ ^ d - c * poly G (fun _ => c) (univ.erase r) ^ d := by
  have h := poly_insert (fork d G r) (fun _ => c) (notMem_erase none univ)
  rw [insert_erase (mem_univ _), fork_minus, fork_clear, forest_poly, forest_poly,
    card_univ, Fintype.card_fin] at h
  exact h

end ExpandersDiscrepancyAndTucker.Events
