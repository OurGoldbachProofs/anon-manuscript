import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

structure TreePieces (V : Type) where
  dist : V → V → ℕ
  ecc : V → ℕ
  D : ℕ
  active : V → Prop

def TreePieces.Rel (A : TreePieces V) (x y : V) : Prop :=
  x = y ∨ A.dist x y + A.D < A.ecc x + A.ecc y

structure TreePieces.Valid (A : TreePieces V) : Prop where
  eqv : Equivalence A.Rel
  cross : ∀ x y, ¬ A.Rel x y → A.dist x y + A.D = A.ecc x + A.ecc y

def TreePieces.key (A : TreePieces V) (S : Finset V) : Set (TreePieces V × Finset V) :=
  {z | ∃ p : Equiv.Perm V, S.map p.toEmbedding = z.2 ∧
    (∀ x ∈ S, A.ecc x = z.1.ecc (p x)) ∧
    (∀ x ∈ S, ∀ y ∈ S, A.dist x y = z.1.dist (p x) (p y))}

theorem TreePieces.key_self (A : TreePieces V) (S : Finset V) : (A,S) ∈ A.key S :=
  ⟨Equiv.refl _, Finset.map_refl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem TreePieces.key_subset {A B : TreePieces V} {S T : Finset V}
    (h : (B,T) ∈ A.key S) : B.key T ⊆ A.key S := by
  obtain ⟨p,hp,he,hd⟩ := h
  have hm (x) (hx : x ∈ S) : p x ∈ T := by
    change S.map p.toEmbedding = T at hp
    rw [← hp]
    exact Finset.mem_map_of_mem _ hx
  rintro ⟨C,U⟩ ⟨q,hq,hg,hf⟩
  refine ⟨p.trans q, ?_, fun x hx => (he x hx).trans (hg _ (hm x hx)),
    fun x hx y hy => (hd x hx y hy).trans (hf _ (hm x hx) _ (hm y hy))⟩
  change (S.map (p.toEmbedding.trans q.toEmbedding)) = U
  rw [← Finset.map_map, hp]
  exact hq

theorem TreePieces.key_swap {A B : TreePieces V} {S T : Finset V}
    (h : (B,T) ∈ A.key S) : (A,S) ∈ B.key T := by
  obtain ⟨p,hp,he,hd⟩ := h
  change S.map p.toEmbedding = T at hp
  subst T
  refine ⟨p.symm, ?_, ?_, ?_⟩
  · rw [Finset.map_map]
    have e : p.toEmbedding.trans p.symm.toEmbedding = Function.Embedding.refl V :=
      Function.Embedding.ext (fun x => p.symm_apply_apply x)
    rw [e, Finset.map_refl]
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    simpa using (he a ha).symm
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    simpa using (hd a ha b hb).symm

theorem TreePieces.key_iff {A B : TreePieces V} {S T : Finset V} :
    A.key S = B.key T ↔ ∃ p : Equiv.Perm V, S.map p.toEmbedding = T ∧
    (∀ x ∈ S, A.ecc x = B.ecc (p x)) ∧
    (∀ x ∈ S, ∀ y ∈ S, A.dist x y = B.dist (p x) (p y)) := by
  constructor
  · intro h
    change (B,T) ∈ A.key S
    rw [h]
    exact B.key_self T
  · intro h
    have hm : (B,T) ∈ A.key S := h
    exact Set.Subset.antisymm (key_subset (key_swap hm)) (key_subset hm)

variable [Fintype V]

noncomputable def TreePieces.part (A : TreePieces V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (A.Rel x)

theorem TreePieces.mem_part (A : TreePieces V) (x y : V) :
    y ∈ A.part x ↔ A.Rel x y := by
  classical
  simp [TreePieces.part]

theorem TreePieces.self_part (A : TreePieces V) (x : V) : x ∈ A.part x :=
  (A.mem_part x x).mpr (Or.inl rfl)

theorem TreePieces.part_eq {A : TreePieces V} (ha : A.Valid) (x y : V) :
    A.part x = A.part y ↔ A.Rel x y := by
  constructor
  · intro h
    rw [← A.mem_part, h]
    exact A.self_part y
  · intro h
    ext z
    rw [A.mem_part, A.mem_part]
    exact ⟨fun e => ha.eqv.trans (ha.eqv.symm h) e, fun e => ha.eqv.trans h e⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {A B : TreePieces V}

noncomputable def TreePieces.blocks (A : TreePieces V) : Finset (Finset V) :=
  Finset.univ.image A.part

noncomputable def TreePieces.block (A : TreePieces V) (x : V) : A.blocks :=
  ⟨A.part x, Finset.mem_image_of_mem A.part (Finset.mem_univ x)⟩

theorem TreePieces.block_eq (ha : A.Valid) (x : V) (S : A.blocks) :
    A.block x = S ↔ x ∈ S.val := by
  rcases S with ⟨S,hS⟩
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hS
  rw [Subtype.ext_iff]
  change A.part x = A.part y ↔ x ∈ A.part y
  rw [eq_comm, TreePieces.part_eq ha, A.mem_part]

theorem TreePieces.block_pos (A : TreePieces V) (S : A.blocks) : 0 < S.val.card := by
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp S.property
  rw [← hx]
  exact Finset.card_pos.mpr ⟨x, A.self_part x⟩

theorem TreePieces.weighted_sum (ha : A.Valid) (f : A.blocks → ℕ) :
    (∑ x : V, f (A.block x)) = ∑ S : A.blocks, S.val.card * f S := by
  have h (S : A.blocks) : (∑ x : V, if A.block x = S then f S else 0) = S.val.card * f S := by
    simp only [TreePieces.block_eq ha, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  simp_rw [← h]
  rw [Finset.sum_comm]
  simp

theorem TreePieces.key_width (t : Set (TreePieces V × Finset V)) :
    ∃ m : ℕ, 0 < m ∧ ∀ (C : TreePieces V) (S : C.blocks), C.key S.val = t → S.val.card = m := by
  by_cases h : ∃ (C : TreePieces V) (S : C.blocks), C.key S.val = t
  · obtain ⟨C,S,rfl⟩ := h
    refine ⟨S.val.card, C.block_pos S, ?_⟩
    intro E T he
    obtain ⟨p,hp,_⟩ := TreePieces.key_iff.mp he
    rw [← hp, Finset.card_map]
  · exact ⟨1, Nat.zero_lt_one, fun C S hs => (h ⟨C,S,hs⟩).elim⟩

variable [DecidableEq (Set (TreePieces V × Finset V))]

theorem TreePieces.mass_eq (ha : A.Valid) (t : Set (TreePieces V × Finset V)) (m : ℕ)
    (hm : ∀ S : A.blocks, A.key S.val = t → S.val.card = m) :
    (∑ x, if A.key (A.part x) = t then 1 else 0 : ℕ) =
      m * Fintype.card {S : A.blocks // A.key S.val = t} := by
  have hw := TreePieces.weighted_sum ha (fun S => if A.key S.val = t then 1 else 0)
  refine hw.trans ?_
  rw [Fintype.card_subtype, ← Nat.cast_id (Finset.univ.filter fun S : A.blocks => A.key S.val = t).card, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases he : A.key S.val = t
  · rw [hm S he]
  · simp [he]

theorem TreePieces.blocks_equiv (ha : A.Valid) (hb : B.Valid)
    (he : ∀ t, (∑ x, if A.key (A.part x) = t then 1 else 0 : ℕ) =
      ∑ x, if B.key (B.part x) = t then 1 else 0) :
    ∃ q : A.blocks ≃ B.blocks, ∀ S, A.key S.val = B.key (q S).val := by
  have hc (t : Set (TreePieces V × Finset V)) :
      Fintype.card {S : A.blocks // A.key S.val = t} =
      Fintype.card {S : B.blocks // B.key S.val = t} := by
    obtain ⟨m,hp,hm⟩ := TreePieces.key_width t
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← TreePieces.mass_eq ha t m (hm A), ← TreePieces.mass_eq hb t m (hm B)]
    exact he t
  let e (t : Set (TreePieces V × Finset V)) := Fintype.equivOfCardEq (hc t)
  exact ⟨(Equiv.sigmaFiberEquiv (fun S : A.blocks => A.key S.val)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (fun S : B.blocks => B.key S.val))),
    fun S => (e _ ⟨S, rfl⟩).property.symm⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {A B : TreePieces V}

-- The labels distinguish internal metric spaces decorated by eccentricity.
-- Across different blocks equality in the distance bound recovers every entry.
theorem TreePieces.assemble (ha : A.Valid) (hb : B.Valid) (hd : A.D = B.D)
    (q : A.blocks ≃ B.blocks) (hq : ∀ S, A.key S.val = B.key (q S).val) :
    ∃ p : Equiv.Perm V, (∀ x, A.ecc x = B.ecc (p x)) ∧
      ∀ x y, A.dist x y = B.dist (p x) (p y) := by
  have hw (S : A.blocks) := TreePieces.key_iff.mp (hq S)
  choose r hr using hw
  let g (x : V) := r (A.block x) x
  have hg (x : V) : B.block (g x) = q (A.block x) := by
    rw [TreePieces.block_eq hb, ← (hr _).1]
    exact Finset.mem_map_of_mem _ (A.self_part x)
  have hi : Function.Injective g := by
    intro x y h
    have he : A.block x = A.block y := q.injective
      ((hg x).symm.trans ((congrArg B.block h).trans (hg y)))
    apply (r (A.block y)).injective
    unfold g at h
    rwa [he] at h
  have he (x : V) : A.ecc x = B.ecc (g x) := (hr (A.block x)).2.1 x (A.self_part x)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi), he, ?_⟩
  intro x y
  change A.dist x y = B.dist (g x) (g y)
  by_cases h : A.block x = A.block y
  · have hy : y ∈ (A.block x).val := by rw [h]; exact A.self_part y
    unfold g
    rw [← h]
    exact (hr (A.block x)).2.2 _ (A.self_part x) _ hy
  · have hn : ¬ A.Rel x y := fun e => h (Subtype.ext ((TreePieces.part_eq ha x y).mpr e))
    have hb' : ¬ B.Rel (g x) (g y) := by
      intro e
      have ht : B.block (g x) = B.block (g y) :=
        Subtype.ext ((TreePieces.part_eq hb _ _).mpr e)
      rw [hg,hg] at ht
      exact h (q.injective ht)
    apply Nat.add_right_cancel (m := A.D)
    rw [ha.cross _ _ hn, hd, hb.cross _ _ hb', he, he]

theorem TreePieces.glue (ha : A.Valid) (hb : B.Valid) (hd : A.D = B.D)
    (he : ∀ t : Set (TreePieces V × Finset V), by
      classical
      exact (∑ x, if A.key (A.part x) = t then 1 else 0 : ℕ) =
        ∑ x, if B.key (B.part x) = t then 1 else 0) :
    ∃ p : Equiv.Perm V, ∀ x y, A.dist x y = B.dist (p x) (p y) := by
  classical
  obtain ⟨q,hq⟩ := TreePieces.blocks_equiv ha hb he
  obtain ⟨p,_,hp⟩ := TreePieces.assemble ha hb hd q hq
  exact ⟨p,hp⟩

end GraphReconstructionDeckAndAlgebraicSystems
