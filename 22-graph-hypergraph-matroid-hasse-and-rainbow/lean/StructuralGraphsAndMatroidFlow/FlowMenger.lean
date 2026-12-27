module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Set
namespace Paths
variable {V : Type*} {R Q : V → V → Prop} {A B C U W : Set V} {a b x y : V}

inductive Walk (R : V → V → Prop) (U : Set V) (a : V) : V → Prop
  | stay (h : a ∈ U) : Walk R U a a
  | step {x y : V} (p : Walk R U a x) (e : R x y) (h : y ∈ U) : Walk R U a y

lemma Walk.last (p : Walk R U a b) : b ∈ U := by cases p <;> assumption

lemma Walk.join (p : Walk R U a x) (q : Walk R U x b) : Walk R U a b := by
  induction q with
  | stay => exact p
  | step _ e h ih => exact ih.step e h

lemma Walk.mono (p : Walk R U a b) (hr : ∀ i j, R i j → Q i j) (hu : U ⊆ W) :
    Walk Q W a b := by
  induction p with
  | stay h => exact .stay (hu h)
  | step _ e h ih => exact ih.step (hr _ _ e) (hu h)

lemma Walk.rev (p : Walk R U a b) : Walk (Function.swap R) U b a := by
  induction p with
  | stay h => exact .stay h
  | step p e h ih => exact (Walk.step (R := Function.swap R) (.stay h) e p.last).join ih

def Link (R : V → V → Prop) (A B U : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, Walk R U a b

def Blocks (R : V → V → Prop) (A B C : Set V) : Prop :=
  ∀ ⦃U⦄, Link R A B U → ∃ z ∈ C, z ∈ U

def Pack (R : V → V → Prop) (A B : Set V) (n : ℕ) : Prop :=
  ∃ p : Fin n → Set V, (∀ i, Link R A B (p i)) ∧ ∀ i j z, z ∈ p i → z ∈ p j → i = j

def Solved (R : V → V → Prop) (A B : Set V) : Prop :=
  ∃ C, Blocks R A B C ∧ Pack R A B C.ncard

lemma pack_bound [Finite V] {n : ℕ} (hp : Pack R A B n) (hc : Blocks R A B C) :
    n ≤ C.ncard := by
  obtain ⟨p,h,d⟩ := hp
  choose f hf hpf using fun i => hc (h i)
  have hin : Function.Injective (fun i => (⟨f i,hf i⟩ : C)) := by
    intro i j eq
    have e : f i = f j := congrArg Subtype.val eq
    exact d i j _ (hpf i) (e.symm ▸ hpf j)
  simpa using Nat.card_le_card_of_injective _ hin

lemma reversed (h : Solved R A B) : Solved (Function.swap R) B A := by
  obtain ⟨C,hc,p,hp,d⟩ := h
  refine ⟨C,?_,p,?_,d⟩
  · rintro U ⟨b,hb,a,ha,q⟩
    exact hc ⟨a,ha,b,hb,q.rev⟩
  · intro i
    obtain ⟨a,ha,b,hb,q⟩ := hp i
    exact ⟨b,hb,a,ha,q.rev⟩

lemma through (h : Blocks R A B C) (ha : a ∈ A) (hb : b ∈ B) (p : Walk R U a b) :
    ∃ z ∈ C, Walk R U a z := by
  by_contra! hn
  have hq : ∀ v, Walk R U a v → Walk R (U \ C) a v := by
    intro v q
    induction q with
    | stay h => exact .stay ⟨h,fun hc => hn _ hc (.stay h)⟩
    | step q e h ih => exact ih.step e ⟨h,fun hc => hn _ hc (q.step e h)⟩
  obtain ⟨z,hz,_,hz'⟩ := h ⟨a,ha,b,hb,hq _ p⟩
  exact hz' hz

lemma enlargedBlock (h : Blocks R A B C) (h' : Blocks R A (insert x C) W)
    (he : ∀ i j, Q i j → R i j ∨ i = x) : Blocks Q A B W := by
  rintro U ⟨a,ha,b,hb,q⟩
  have aux : Walk R U a b ∨ Walk R U a x := by
    clear hb
    induction q with
    | stay h => exact .inl (.stay h)
    | @step i j _ e hj ih =>
      rcases ih with ih | ih
      · rcases he i j e with e | rfl
        · exact .inl (ih.step e hj)
        · exact .inr ih
      · exact .inr ih
  rcases aux with p | p
  · obtain ⟨z,hz,q⟩ := through h ha hb p
    exact h' ⟨a,ha,z,mem_insert_of_mem _ hz,q⟩
  · exact h' ⟨a,ha,x,mem_insert _ _,p⟩

lemma trim (ha : a ∈ A) (p : Walk R U a b)
    (h : ∀ z ∈ U, z ∈ C → z = b) :
    ∃ W ⊆ U, Walk R W a b ∧ ∀ z ∈ W, z = b ∨ ∃ v ∈ A, Walk R (W \ C) v z := by
  let W := {z | z = b ∨ Walk R (U \ C) a z}
  have lift (v) (r : Walk R (U \ C) a v) : Walk R (W \ C) a v := by
    induction r with
    | stay hv => exact .stay ⟨.inr (.stay hv),hv.2⟩
    | step r e hv ih => exact ih.step e ⟨.inr (r.step e hv),hv.2⟩
  have aux (z) (q : Walk R U a z) : Walk R (U \ C) a z ∨ Walk R W a b := by
    induction q with
    | stay hv =>
      by_cases he : a = b
      · subst b; exact .inr (.stay (.inl rfl))
      · exact .inl (.stay ⟨hv,fun hc => he (h _ hv hc)⟩)
    | @step i j _ e hj ih =>
      rcases ih with q | q
      · by_cases he : j = b
        · subst j
          exact .inr (((lift _ q).mono (fun _ _ => id) sdiff_subset).step e (.inl rfl))
        · exact .inl (q.step e ⟨hj,fun hc => he (h _ hj hc)⟩)
      · exact .inr q
  refine ⟨W,?_,?_,?_⟩
  · rintro z (rfl|q)
    · exact p.last
    · exact q.last.1
  · exact (aux b p).elim (fun r => (lift b r).mono (fun _ _ => id) sdiff_subset) id
  · rintro z (e|q)
    · exact .inl e
    · exact .inr ⟨a,ha,lift _ q⟩

def target (C : Set V) (x : V) : Option C → V
  | none => x
  | some i => i.val

def Side (R : V → V → Prop) (A C : Set V) (x : V) : Prop :=
  ∃ p : Option C → Set V, (∀ i j z, z ∈ p i → z ∈ p j → i = j) ∧
    ∀ i, (∃ a ∈ A, Walk R (p i) a (target C x i)) ∧
      ∀ z ∈ p i, (∃ c : C, i = some c ∧ z = c.val) ∨ ∃ a ∈ A, Walk R Cᶜ a z

variable [Finite V]

lemma makeSide (hx : x ∉ C) (hp : Pack R A (insert x C) (C.ncard + 1)) :
    Side R A C x := by
  classical
  let _ := Fintype.ofFinite C
  obtain ⟨p,h,d⟩ := hp
  choose a ha b hb q using h
  have ex (i) : ∃ j : Option C, target C x j = b i := by
    rcases hb i with e|e
    · exact ⟨none,e.symm⟩
    · exact ⟨some ⟨_,e⟩,rfl⟩
  choose f hf using ex
  have bf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun i j e => d i j (b i) (q i).last ?_,by rw [Fintype.card_fin, Fintype.card_option, ← Nat.card_eq_fintype_card]; rfl⟩
    rw [← hf, e, hf]
    exact (q j).last
  let g := (Equiv.ofBijective f bf).symm
  have he (i) : f (g i) = i := (Equiv.ofBijective f bf).apply_symm_apply _
  have ht (i) : target C x i = b (g i) := (congrArg (target C x) (he i)).symm.trans (hf _)
  have uniq (i) (z : V) (hz : z ∈ p i) (hc : z ∈ C) : z = b i := by
    let l : Option C := some ⟨z,hc⟩
    have e : z = b (g l) := ht l
    have hi := d i (g l) z hz (e.symm ▸ (q _).last)
    exact e.trans (congrArg b hi.symm)
  choose W sub hw reach using fun i => trim (ha i) (q i) (uniq i)
  refine ⟨fun i => W (g i),fun i j z hi hj => g.injective (d _ _ z (sub _ hi) (sub _ hj)),?_⟩
  intro i
  refine ⟨⟨a (g i),ha _,(ht i).symm ▸ hw _⟩,?_⟩
  intro z hz
  rcases reach _ _ hz with e | ⟨v,hv,r⟩
  · cases i with
    | some j => exact .inl ⟨j,rfl,e.trans (ht _).symm⟩
    | none =>
      refine .inr ⟨_,ha (g none),e.symm ▸ (hw (g none)).mono (fun _ _ => id) ?_⟩
      intro w h hn
      apply hx
      have eq : w = x := (uniq _ _ (sub _ h) hn).trans (ht none).symm
      exact eq ▸ hn
  · exact .inr ⟨_,hv,r.mono (fun _ _ => id) (fun _ hu => hu.2)⟩

lemma branch (h : Blocks R A B C) (p : Pack R A B C.ncard) (hs : Solved R A (insert x C))
    (le : ∀ i j, R i j → Q i j) (he : ∀ i j, Q i j → R i j ∨ i = x) :
    Solved Q A B ∨ (x ∉ C ∧ Side R A C x) := by
  obtain ⟨W,hw,hp⟩ := hs
  have hb := enlargedBlock h hw he
  obtain ⟨u,hu,d⟩ := p
  have pq : Pack Q A B C.ncard := by
    refine ⟨u,?_,d⟩
    intro i
    obtain ⟨a,ha,b,hb',q⟩ := hu i
    exact ⟨a,ha,b,hb',q.mono le Subset.rfl⟩
  have hn := pack_bound pq hb
  have hn' : W.ncard ≤ (insert x C).ncard := pack_bound hp (fun _ ⟨_,_,b,e,q⟩ => ⟨b,e,q.last⟩)
  rcases hn.eq_or_lt with e | e
  · exact .inl ⟨W,hb,e ▸ pq⟩
  have hx : x ∉ C := by intro hx; rw [insert_eq_of_mem hx] at hn'; exact e.not_ge hn'
  rw [ncard_insert_of_notMem hx] at hn'
  exact .inr ⟨hx,makeSide hx ((show W.ncard = C.ncard + 1 by omega) ▸ hp)⟩

theorem addArc (x y : V) (ih : ∀ A B, Solved R A B)
    (le : ∀ i j, R i j → Q i j) (he : ∀ i j, Q i j → R i j ∨ i = x ∧ j = y)
    (hxy : Q x y) : Solved Q A B := by
  classical
  obtain ⟨C,hc,hp⟩ := ih A B
  rcases branch hc hp (ih A _) le (fun i j e => (he i j e).imp_right And.left) with
    h | ⟨hx,p,dp,hp'⟩
  · exact h
  have hr : Blocks (Function.swap R) B A C := fun _ ⟨b,hb,a,ha,q⟩ => hc ⟨a,ha,b,hb,q.rev⟩
  have hpr : Pack (Function.swap R) B A C.ncard := by
    obtain ⟨r,h,d⟩ := hp
    refine ⟨r,?_,d⟩
    intro i
    obtain ⟨a,ha,b,hb,q⟩ := h i
    exact ⟨b,hb,a,ha,q.rev⟩
  rcases branch (x := y) (Q := Function.swap Q) hr hpr (reversed (ih _ B))
      (fun i j => le j i) (fun i j e => (he j i e).imp_right And.right) with
    h | ⟨_,q,dq,hq'⟩
  · exact reversed h
  have cross (i j : Option C) (z) (hi : z ∈ p i) (hj : z ∈ q j) : i = j := by
    rcases (hp' i).2 z hi with ⟨u,rfl,rfl⟩ | ⟨a,ha,r⟩
    · rcases (hq' j).2 _ hj with ⟨v,rfl,e⟩ | ⟨_,_,t⟩
      · rw [Subtype.ext e]
      · exact (t.last u.property).elim
    · rcases (hq' j).2 _ hj with ⟨v,rfl,rfl⟩ | ⟨b,hb,t⟩
      · exact (r.last v.property).elim
      · obtain ⟨w,hw,hn⟩ := hc ⟨a,ha,b,hb,r.join t.rev⟩
        exact (hn hw).elim
  have hblock : Blocks Q A B (insert x C) :=
    enlargedBlock hc (fun _ ⟨_,_,b,h,q⟩ => ⟨b,h,q.last⟩)
      (fun i j e => (he i j e).imp_right And.left)
  refine ⟨_,hblock,?_⟩
  rw [ncard_insert_of_notMem hx]
  let _ := Fintype.ofFinite C
  let f : Fin (C.ncard + 1) ≃ Option C := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_option,← Nat.card_eq_fintype_card]; rfl)
  refine ⟨fun i => p (f i) ∪ q (f i),?_,?_⟩
  · intro i
    obtain ⟨a,ha,r⟩ := (hp' (f i)).1
    obtain ⟨b,hb,t⟩ := (hq' (f i)).1
    have r' := r.mono le (subset_union_left (t := q (f i)))
    have t' := t.rev.mono le (subset_union_right (s := p (f i)))
    refine ⟨a,ha,b,hb,Walk.join ?_ t'⟩
    have hy := t'.rev.last
    suffices ∀ l, Walk Q (p (f i) ∪ q (f i)) a (target C x l) →
        target C y l ∈ p (f i) ∪ q (f i) → Walk Q (p (f i) ∪ q (f i)) a (target C y l) from
      this _ r' hy
    intro l r' hy
    cases l with
    | none => exact r'.step hxy hy
    | some c => exact r'
  · rintro i j z (hi|hi) (hj|hj)
    · exact f.injective (dp _ _ _ hi hj)
    · exact f.injective (cross _ _ _ hi hj)
    · exact f.injective (cross _ _ _ hj hi).symm
    · exact f.injective (dq _ _ _ hi hj)

theorem vertexMenger (R : V → V → Prop) (A B : Set V) : Solved R A B := by
  classical
  suffices ∀ T : Set (V × V), ∀ S H : Set V, Solved (fun i j => (i,j) ∈ T) S H from
    this {p | R p.1 p.2} A B
  intro T
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty =>
    intro S H
    let f := (Finite.equivFin (↥(S ∩ H))).symm
    refine ⟨S ∩ H,?_,fun i => {(f i).val},fun i =>
      ⟨_,(f i).property.1,_,(f i).property.2,.stay rfl⟩,?_⟩
    · rintro U ⟨a,ha,b,hb,q⟩
      cases q with
      | stay h => exact ⟨_,⟨ha,hb⟩,h⟩
      | step _ e => exact e.elim
    · intro i j z hi hj
      exact f.injective (Subtype.ext ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj)))
  | @insert p T _ _ ih =>
    intro S H
    exact addArc p.1 p.2 ih (fun _ _ => mem_insert_of_mem _)
      (fun i j e => (mem_insert_iff.mp e).symm.imp_right Prod.mk.inj) (mem_insert _ _)

end Paths

end StructuralGraphsAndMatroidFlow
