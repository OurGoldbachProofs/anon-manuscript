import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeReweight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

def TreePieces.Locality (A B : TreePieces V) : Prop :=
  ∀ X ∈ ({A,B} : Set (TreePieces V)), ∀ Y ∈ ({A,B} : Set (TreePieces V)),
    ∀ x y (p : Equiv.Perm V), (X.part x).map p.toEmbedding = Y.part y →
    (∀ u ∈ X.part x, X.ecc u = Y.ecc (p u)) →
    (∀ u ∈ X.part x, ∀ w ∈ X.part x, X.dist u w = Y.dist (p u) (p w)) →
    ∀ u ∈ X.part x, (X.active u ↔ Y.active (p u))

variable [DecidableEq V]

theorem TreePieces.live_part_map {X Y : TreePieces V} {x y : V} (p : Equiv.Perm V)
    (hm : (X.part x).map p.toEmbedding = Y.part y)
    (he : ∀ u ∈ X.part x, X.active u ↔ Y.active (p u)) :
    (X.live ∩ X.part x).map p.toEmbedding = Y.live ∩ Y.part y := by
  rw [Finset.map_inter, ← hm]
  ext v
  obtain ⟨u,rfl⟩ := p.surjective v
  change p.toEmbedding u ∈ _ ↔ p.toEmbedding u ∈ _
  rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_map', Finset.mem_map',
    X.live_iff, Y.live_iff]
  exact and_congr_left fun h => he u h

theorem TreePieces.outside_add (A : TreePieces V) (x : V) :
    A.outside x + (A.live ∩ A.part x).card = A.live.card := by
  have h : (A.live ∩ A.part x).card = ∑ a ∈ A.live, if a ∈ A.part x then 1 else 0 := by
    rw [Finset.sum_ite_mem]
    simp
  rw [h, TreePieces.outside, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _a ∈ A.live, (1 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      by_cases ha : a ∈ A.part x <;> simp [ha]
    _ = _ := by simp

theorem TreePieces.locals {A B X Y : TreePieces V} (hl : A.Locality B)
    (hX : X ∈ ({A,B} : Set (TreePieces V))) (hY : Y ∈ ({A,B} : Set (TreePieces V)))
    {x y : V} (hk : X.key (X.part x) = Y.key (Y.part y)) :
    (X.live ∩ X.part x).card = (Y.live ∩ Y.part y).card ∧
      ∀ t, X.inside x t = Y.inside y t := by
  obtain ⟨p,hm,he,hd⟩ := TreePieces.key_iff.mp hk
  have ha := TreePieces.live_part_map p hm (hl X hX Y hY x y p hm he hd)
  constructor
  · rw [← ha, Finset.card_map]
  intro t
  rw [TreePieces.inside, TreePieces.inside, Finset.sum_ite_mem, Finset.sum_ite_mem,
    ← ha, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  apply TreePieces.vote_key
  apply TreePieces.key_iff.mpr
  exact ⟨p, by rw [Finset.map_erase, hm],
    fun u hu => he u (Finset.mem_erase.mp hu).2,
    fun u hu w hw => hd u (Finset.mem_erase.mp hu).2 w (Finset.mem_erase.mp hw).2⟩

theorem TreePieces.outside_key {A B X Y : TreePieces V} (hl : A.Locality B)
    (hc : A.live.card = B.live.card)
    (hX : X ∈ ({A,B} : Set (TreePieces V))) (hY : Y ∈ ({A,B} : Set (TreePieces V)))
    {x y : V} (hk : X.key (X.part x) = Y.key (Y.part y)) :
    X.outside x = Y.outside y := by
  have e := (TreePieces.locals hl hX hY hk).1
  have tot (Z : TreePieces V) (hZ : Z ∈ ({A,B} : Set (TreePieces V))) :
      Z.live.card = B.live.card := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl|rfl
    · exact hc
    · rfl
  have xsum := X.outside_add x
  have ysum := Y.outside_add y
  rw [tot X hX, e] at xsum
  rw [tot Y hY] at ysum
  exact Nat.add_right_cancel (xsum.trans ysum.symm)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

theorem TreePieces.split_votes (A : TreePieces V) (u : Finset (TreePieces.Kind V))
    (h : A.branchSupport ⊆ u) (w : V → ℕ) :
    ∑ x, w x = ∑ t ∈ u, ∑ x, w x * A.vote (A.part x) t := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he : A.key (A.part x) ∈ u :=
    h ((A.branchSupport_iff _).mpr ⟨x,rfl⟩)
  rw [← Finset.mul_sum]
  simp [TreePieces.vote, Finset.sum_ite_eq, he]

theorem TreePieces.factor_vote (A : TreePieces V) (w : V → ℕ)
    (t : TreePieces.Kind V) (r : ℕ) (h : ∀ x, A.key (A.part x) = t → w x = r) :
    ∑ x, w x * A.vote (A.part x) t = r * A.frequency t := by
  classical
  rw [TreePieces.frequency, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : A.key (A.part x) = t
  · rw [h x he]
  · simp [TreePieces.vote, he]

theorem TreePieces.absent (A : TreePieces V) {t : TreePieces.Kind V}
    (h : t ∉ A.branchSupport) : A.frequency t = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x _
  have he : A.key (A.part x) ≠ t := fun eq => h ((A.branchSupport_iff t).mpr ⟨x,eq⟩)
  simp [TreePieces.vote, he]

variable [DecidableEq V]

theorem TreePieces.inside_zero (A C : TreePieces V) (x : V) (S : Finset V)
    (h : (A.part x).card ≤ S.card) : A.inside x (C.key S) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a ∈ A.part x
  · have hn : A.key ((A.part x).erase a) ≠ C.key S := by
      intro he
      have hc := TreePieces.key_card he
      rw [Finset.card_erase_of_mem ha] at hc
      have hp := Finset.card_pos.mpr (show (A.part x).Nonempty from ⟨a,ha⟩)
      omega
    simp [TreePieces.vote, ha, hn]
  · simp [ha]

theorem TreePieces.inside_transfer {A B : TreePieces V} (hl : A.Locality B)
    (C : TreePieces V) (S : Finset V)
    (ih : ∀ X ∈ ({A,B} : Set (TreePieces V)), ∀ x, S.card < (X.part x).card →
      A.frequency (X.key (X.part x)) = B.frequency (X.key (X.part x))) :
    (∑ x, A.inside x (C.key S)) = ∑ x, B.inside x (C.key S) := by
  classical
  let u := A.branchSupport ∪ B.branchSupport
  rw [TreePieces.split_votes A u Finset.subset_union_left,
    TreePieces.split_votes B u Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨X,hX,x,rfl⟩ : ∃ X ∈ ({A,B} : Set (TreePieces V)), ∃ x, X.key (X.part x) = t := by
    rcases Finset.mem_union.mp ht with h|h
    · exact ⟨A,by simp,(A.branchSupport_iff t).mp h⟩
    · exact ⟨B,by simp,(B.branchSupport_iff t).mp h⟩
  have aux (Y : TreePieces V) (hY : Y ∈ ({A,B} : Set (TreePieces V))) :
      (∑ y, Y.inside y (C.key S) * Y.vote (Y.part y) (X.key (X.part x))) =
        X.inside x (C.key S) * Y.frequency (X.key (X.part x)) := by
    apply TreePieces.factor_vote
    intro y hy
    exact (TreePieces.locals hl hY hX hy).2 (C.key S)
  rw [aux A (by simp), aux B (by simp)]
  rcases lt_or_ge S.card (X.part x).card with h|h
  · rw [ih X hX x h]
  · rw [TreePieces.inside_zero _ _ _ _ h, zero_mul, zero_mul]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {A B : TreePieces V}

-- For the current key the surviving coefficient is positive, and
-- deletions inside a part depend only on strictly larger keys.
theorem TreePieces.frequency_step (ha : A.Valid) (hb : B.Valid)
    (hl : A.Locality B) (hc : A.live.card = B.live.card)
    (ht : ∀ t, ∑ a ∈ A.live, A.tally a t = ∑ a ∈ B.live, B.tally a t)
    (C : TreePieces V) (hC : C ∈ ({A,B} : Set (TreePieces V))) (z : V)
    (hp : 0 < C.outside z)
    (ih : ∀ X ∈ ({A,B} : Set (TreePieces V)), ∀ x, (C.part z).card < (X.part x).card →
      A.frequency (X.key (X.part x)) = B.frequency (X.key (X.part x))) :
    A.frequency (C.key (C.part z)) = B.frequency (C.key (C.part z)) := by
  have he := TreePieces.active_balance ha C (C.part z)
  rw [ht, TreePieces.active_balance hb C (C.part z),
    TreePieces.inside_transfer hl C (C.part z) ih] at he
  have h₁ := Nat.add_left_cancel he
  have h₂ := Nat.mul_left_cancel (Nat.succ_pos _) h₁
  have factor (X : TreePieces V) (hX : X ∈ ({A,B} : Set (TreePieces V))) :
      (∑ x, X.outside x * X.vote (X.part x) (C.key (C.part z))) =
        C.outside z * X.frequency (C.key (C.part z)) :=
    TreePieces.factor_vote X X.outside _ _ fun _ h => TreePieces.outside_key hl hc hX hC h
  rw [factor B (by simp), factor A (by simp)] at h₂
  exact Nat.mul_left_cancel hp h₂.symm

theorem TreePieces.descend (ha : A.Valid) (hb : B.Valid)
    (hl : A.Locality B) (hc : A.live.card = B.live.card)
    (ht : ∀ t, ∑ a ∈ A.live, A.tally a t = ∑ a ∈ B.live, B.tally a t)
    (hp : ∀ X ∈ ({A,B} : Set (TreePieces V)), ∀ x, 0 < X.outside x)
    (C : TreePieces V) (hC : C ∈ ({A,B} : Set (TreePieces V))) (z : V) :
    A.frequency (C.key (C.part z)) = B.frequency (C.key (C.part z)) := by
  generalize hn : Fintype.card V - (C.part z).card = n
  induction n using Nat.strong_induction_on generalizing C z with
  | ind n ih =>
    apply TreePieces.frequency_step ha hb hl hc ht C hC z (hp C hC z)
    intro X hX x hx
    have hbound := Finset.card_le_univ (X.part x)
    exact ih (Fintype.card V - (X.part x).card) (by omega) X hX x rfl

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {A B : TreePieces V}

theorem TreePieces.cancel (ha : A.Valid) (hb : B.Valid) (hd : A.D = B.D)
    (multi : ∀ x, ∃ v, A.active v ∧ ¬ A.Rel x v)
    (multi' : ∀ x, ∃ v, B.active v ∧ ¬ B.Rel x v)
    (locality : ∀ X ∈ ({A,B} : Set (TreePieces V)), ∀ Y ∈ ({A,B} : Set (TreePieces V)),
      ∀ x y (p : Equiv.Perm V), (X.part x).map p.toEmbedding = Y.part y →
      (∀ u ∈ X.part x, X.ecc u = Y.ecc (p u)) →
      (∀ u ∈ X.part x, ∀ w ∈ X.part x, X.dist u w = Y.dist (p u) (p w)) →
      ∀ u ∈ X.part x, (X.active u ↔ Y.active (p u)))
    (q : Equiv.Perm V) (eq : ∀ a, A.active a ↔ B.active (q a))
    (cards : ∀ a, A.active a → ∃ p : Equiv.Perm V, p a = q a ∧
      (∀ x, x ≠ a → A.ecc x = B.ecc (p x)) ∧
      (∀ x y, x ≠ a → y ≠ a → A.dist x y = B.dist (p x) (p y))) :
    ∀ t : Set (TreePieces V × Finset V), by
      classical
      exact (∑ x, if A.key (A.part x) = t then 1 else 0 : ℕ) =
        ∑ x, if B.key (B.part x) = t then 1 else 0 := by
  classical
  have hc : A.live.card = B.live.card := by
    rw [← TreePieces.map_live q eq, Finset.card_map]
  have hp : ∀ X ∈ ({A,B} : Set (TreePieces V)), ∀ x, 0 < X.outside x := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl|rfl
    · exact TreePieces.outside_pos multi
    · exact TreePieces.outside_pos multi'
  have main := TreePieces.descend ha hb locality hc (TreePieces.transfer_tally hd q eq cards) hp
  intro t
  change A.frequency t = B.frequency t
  by_cases hA : t ∈ A.branchSupport
  · obtain ⟨x,rfl⟩ := (A.branchSupport_iff t).mp hA
    exact main A (by simp) x
  by_cases hB : t ∈ B.branchSupport
  · obtain ⟨x,rfl⟩ := (B.branchSupport_iff t).mp hB
    exact main B (by simp) x
  rw [A.absent hA, B.absent hB]

end GraphReconstructionDeckAndAlgebraicSystems
