import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreePieces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- Reinsert the erased point symmetrically within its original part.
theorem treeReweight (S : Finset V) (a : V) (k : ℕ) (f : V → ℕ)
    (hf : ∀ x ∈ S, f x = f a) (hs : f a ≠ 0 → S.card = k + 1) :
    (k + 1) * (∑ x, if x = a then 0 else f x) =
      ∑ x, if x ∈ S then k * f x else (k + 1) * f x := by
  have h₁ : (∑ x, if x = a then 0 else f x) + f a = ∑ x, f x := by
    have he : (∑ x : V, if x = a then f a else 0) = f a := by simp
    calc
      _ = (∑ x, if x = a then 0 else f x) + ∑ x : V, if x = a then f a else 0 :=
        congrArg (_ + ·) he.symm
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases h : x = a <;> simp [h]
  have h₂ : (∑ x, if x ∈ S then f x else 0) = (k + 1) * f a := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_eq_card_nsmul hf, nsmul_eq_mul, Nat.cast_id]
    by_cases h : f a = 0
    · simp [h]
    · rw [hs h]
  apply Nat.add_right_cancel (m := (k + 1) * f a)
  rw [← Nat.mul_add, h₁, ← h₂, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases h : x ∈ S <;> simp [h, add_mul]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

abbrev TreePieces.Kind (V : Type) := Set (TreePieces V × Finset V)

noncomputable def TreePieces.vote (A : TreePieces V) (S : Finset V)
    (t : TreePieces.Kind V) : ℕ := by
  classical
  exact if A.key S = t then 1 else 0

theorem TreePieces.vote_nonzero {A : TreePieces V} {S : Finset V}
    {t : TreePieces.Kind V} (h : A.vote S t ≠ 0) : A.key S = t := by
  classical
  by_contra ne
  simp [TreePieces.vote, ne] at h

theorem TreePieces.vote_key {A B : TreePieces V} {S T : Finset V}
    (h : A.key S = B.key T) (t : TreePieces.Kind V) : A.vote S t = B.vote T t := by
  classical
  simp only [TreePieces.vote, h]

theorem TreePieces.key_card {A B : TreePieces V} {S T : Finset V}
    (h : A.key S = B.key T) : S.card = T.card := by
  obtain ⟨p, rfl, _⟩ := TreePieces.key_iff.mp h
  exact (Finset.card_map _).symm

variable [Fintype V]

noncomputable def TreePieces.live (A : TreePieces V) : Finset V := by
  classical
  exact Finset.univ.filter A.active

theorem TreePieces.live_iff (A : TreePieces V) (a : V) : a ∈ A.live ↔ A.active a := by
  classical
  simp [TreePieces.live]

noncomputable def TreePieces.frequency (A : TreePieces V) (t : TreePieces.Kind V) : ℕ :=
  ∑ x, A.vote (A.part x) t

noncomputable def TreePieces.branchSupport (A : TreePieces V) : Finset (TreePieces.Kind V) := by
  classical
  exact Finset.univ.image fun x => A.key (A.part x)

theorem TreePieces.branchSupport_iff (A : TreePieces V) (t : TreePieces.Kind V) :
    t ∈ A.branchSupport ↔ ∃ x, A.key (A.part x) = t := by
  classical
  simp [TreePieces.branchSupport]

variable [DecidableEq V]

noncomputable def TreePieces.tally (A : TreePieces V) (a : V) (t : TreePieces.Kind V) : ℕ :=
  ∑ x, if x = a then 0 else A.vote ((A.part x).erase a) t

noncomputable def TreePieces.inside (A : TreePieces V) (x : V) (t : TreePieces.Kind V) : ℕ :=
  ∑ a ∈ A.live, if a ∈ A.part x then A.vote ((A.part x).erase a) t else 0

noncomputable def TreePieces.outside (A : TreePieces V) (x : V) : ℕ :=
  ∑ a ∈ A.live, if a ∈ A.part x then 0 else 1

theorem TreePieces.outside_pos {A : TreePieces V}
    (h : ∀ x, ∃ v, A.active v ∧ ¬ A.Rel x v) (x : V) : 0 < A.outside x := by
  obtain ⟨a,ha,hr⟩ := h x
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨a, (A.live_iff a).mpr ha, by simp [A.mem_part, hr]⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem TreePieces.tally_balance {A : TreePieces V} (ha : A.Valid)
    (C : TreePieces V) (S : Finset V) (a : V) :
    (S.card + 1) * A.tally a (C.key S) =
    ∑ x, (S.card * (if a ∈ A.part x then A.vote ((A.part x).erase a) (C.key S) else 0)
      + (S.card + 1) * ((if a ∈ A.part x then 0 else 1) * A.vote (A.part x) (C.key S))) := by
  let f (x : V) := A.vote ((A.part x).erase a) (C.key S)
  have hf (x) (hx : x ∈ A.part a) : f x = f a := by
    unfold f
    rw [← (TreePieces.part_eq ha a x).mpr ((A.mem_part a x).mp hx)]
  have hs (h : f a ≠ 0) : (A.part a).card = S.card + 1 := by
    have hc := TreePieces.key_card (TreePieces.vote_nonzero h)
    rw [Finset.card_erase_of_mem (A.self_part a)] at hc
    have hp := Finset.card_pos.mpr (show (A.part a).Nonempty from ⟨a,A.self_part a⟩)
    omega
  refine (treeReweight (A.part a) a S.card f hf hs).trans ?_
  refine Finset.sum_congr rfl ?_
  intro x _
  have hm : x ∈ A.part a ↔ a ∈ A.part x := by
    rw [A.mem_part, A.mem_part]
    exact ⟨ha.eqv.symm, ha.eqv.symm⟩
  by_cases h : a ∈ A.part x <;> simp [hm,h,f]

theorem TreePieces.active_balance {A : TreePieces V} (ha : A.Valid)
    (C : TreePieces V) (S : Finset V) :
    (S.card + 1) * (∑ a ∈ A.live, A.tally a (C.key S)) =
      S.card * (∑ x, A.inside x (C.key S)) +
      (S.card + 1) * (∑ x, A.outside x * A.vote (A.part x) (C.key S)) := by
  rw [Finset.mul_sum]
  simp only [TreePieces.tally_balance ha C S]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [TreePieces.inside, TreePieces.outside, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_add_distrib]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

theorem TreePieces.map_live {A B : TreePieces V} (q : Equiv.Perm V)
    (eq : ∀ x, A.active x ↔ B.active (q x)) : A.live.map q.toEmbedding = B.live := by
  ext y
  obtain ⟨x,rfl⟩ := q.surjective y
  exact (Finset.mem_map' q.toEmbedding).trans
    ((A.live_iff x).trans ((eq x).trans (B.live_iff _).symm))

variable [DecidableEq V]

theorem TreePieces.deleted_part {A B : TreePieces V} (hd : A.D = B.D) (a x : V)
    (hx : x ≠ a) (p : Equiv.Perm V) (he : ∀ u, u ≠ a → A.ecc u = B.ecc (p u))
    (hr : ∀ u v, u ≠ a → v ≠ a → A.dist u v = B.dist (p u) (p v)) :
    A.key ((A.part x).erase a) = B.key ((B.part (p x)).erase (p a)) := by
  apply TreePieces.key_iff.mpr
  refine ⟨p, ?_, fun u hu => he u (Finset.mem_erase.mp hu).1,
    fun u hu v hv => hr u v (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1⟩
  ext w
  obtain ⟨u,rfl⟩ := p.surjective w
  rw [show p u ∈ ((A.part x).erase a).map p.toEmbedding ↔ u ∈ (A.part x).erase a from
    Finset.mem_map' p.toEmbedding, Finset.mem_erase, Finset.mem_erase,
    p.injective.ne_iff, A.mem_part, B.mem_part]
  apply and_congr_right
  intro hu
  simp only [TreePieces.Rel, hd, he x hx, he u hu, hr x u hx hu, p.injective.eq_iff]

theorem TreePieces.transfer_tally {A B : TreePieces V} (hd : A.D = B.D)
    (q : Equiv.Perm V) (eq : ∀ a, A.active a ↔ B.active (q a))
    (cards : ∀ a, A.active a → ∃ p : Equiv.Perm V, p a = q a ∧
      (∀ x, x ≠ a → A.ecc x = B.ecc (p x)) ∧
      (∀ x y, x ≠ a → y ≠ a → A.dist x y = B.dist (p x) (p y)))
    (t : TreePieces.Kind V) :
    ∑ a ∈ A.live, A.tally a t = ∑ a ∈ B.live, B.tally a t := by
  rw [← TreePieces.map_live q eq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨p,hp,he,hr⟩ := cards a ((A.live_iff a).mp ha)
  change A.tally a t = B.tally (q a) t
  rw [← hp, TreePieces.tally, TreePieces.tally]
  apply Fintype.sum_equiv p
  intro x
  by_cases hx : x = a
  · simp [hx]
  · simp only [p.injective.eq_iff, hx, ↓reduceIte]
    exact TreePieces.vote_key (TreePieces.deleted_part hd a x hx p he hr) t

end GraphReconstructionDeckAndAlgebraicSystems
