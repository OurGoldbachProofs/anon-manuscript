module

public import StructuralGraphsAndMatroidFlow.FlowMenger

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Set Paths
variable {V W : Type*}

def bip (R : V → W → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inr y => R x y
  | _, _ => False

def MatchingSize (R : V → W → Prop) (n : ℕ) : Prop :=
  ∃ l : Fin n → V, ∃ r : Fin n → W, Function.Injective l ∧ Function.Injective r ∧
    ∀ i, R (l i) (r i)

def Covers (R : V → W → Prop) (C : Set (V ⊕ W)) : Prop :=
  ∀ x y, R x y → Sum.inl x ∈ C ∨ Sum.inr y ∈ C

lemma dualMatching [Finite V] [Finite W] {n : ℕ} {R : V → W → Prop}
    {C : Set (V ⊕ W)} (hm : MatchingSize R n) (hc : Covers R C) : n ≤ C.ncard := by
  obtain ⟨l,r,hl,hr,h⟩ := hm
  have ex (i) : ∃ z ∈ C, z = Sum.inl (l i) ∨ z = Sum.inr (r i) := by
    rcases hc _ _ (h i) with u|u
    · exact ⟨_,u,.inl rfl⟩
    · exact ⟨_,u,.inr rfl⟩
  choose f hf e using ex
  have hi : Function.Injective (fun i => (⟨f i,hf i⟩ : C)) := by
    intro i j eq
    have hh : f i = f j := congrArg Subtype.val eq
    rcases e i with u|u <;> rcases e j with v|v <;> rw [u,v] at hh
    · exact hl (Sum.inl.inj hh)
    · contradiction
    · contradiction
    · exact hr (Sum.inr.inj hh)
  simpa using Nat.card_le_card_of_injective _ hi

theorem konigEgervary [Finite V] [Finite W] (R : V → W → Prop) :
    ∃ C, Covers R C ∧ MatchingSize R C.ncard := by
  obtain ⟨C,h,p,hp,d⟩ := vertexMenger (bip R) (range Sum.inl) (range Sum.inr)
  refine ⟨C,?_,?_⟩
  · intro x y e
    obtain ⟨z,hz,hz'⟩ := h (U := {Sum.inl x,Sum.inr y})
      ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,.step (.stay (by simp)) e (by simp)⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hz'
    rcases hz' with rfl|rfl
    · exact .inl hz
    · exact .inr hz
  have ex (i) : ∃ x y, R x y ∧ Sum.inl x ∈ p i ∧ Sum.inr y ∈ p i := by
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,q⟩ := hp i
    cases q with
    | @step z _ q e hy =>
      cases z with
      | inr => contradiction
      | inl v => exact ⟨v,y,e,q.last,hy⟩
  choose l r e a b using ex
  exact ⟨l,r,fun i j eq => d _ _ _ (a i) (eq.symm ▸ a j),
    fun i j eq => d _ _ _ (b i) (eq.symm ▸ b j),e⟩

variable [Finite V]

lemma pathPartition [PartialOrder V] {n : ℕ} (l r : Fin n → V)
    (hl : Function.Injective l) (he : ∀ i, l i < r i) :
    ∃ f : V → ↥((range r)ᶜ), ∀ x y, f x = f y → x ≤ y ∨ y ≤ x := by
  let R := fun x y => ∃ i, l i = x ∧ r i = y
  have root (x : V) : ∃ a : ↥((range r)ᶜ), Relation.ReflTransGen R a.val x := by
    induction x using WellFounded.induction (Finite.wellFounded_of_trans_of_irrefl (α := V) (· < ·)) with
    | h x ih =>
      by_cases hx : x ∈ range r
      · obtain ⟨i,rfl⟩ := hx
        obtain ⟨a,ha⟩ := ih _ (he i)
        exact ⟨a,ha.tail ⟨i,rfl,rfl⟩⟩
      · exact ⟨⟨x,hx⟩,.refl⟩
  have le (a b) (p : Relation.ReflTransGen R a b) : a ≤ b := by
    induction p with
    | refl => exact le_rfl
    | tail _ e ih =>
      obtain ⟨i,rfl,rfl⟩ := e
      exact ih.trans (he i).le
  have comp (a x y) (p : Relation.ReflTransGen R a x)
      (q : Relation.ReflTransGen R a y) : x ≤ y ∨ y ≤ x := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .inl (le _ _ q)
    | @head a b e p ih =>
      rcases q.cases_head with rfl|⟨z,e',t⟩
      · exact .inr (le _ _ (p.head e))
      obtain ⟨i,rfl,rfl⟩ := e
      obtain ⟨j,hj,rfl⟩ := e'
      obtain rfl := hl hj
      exact ih t
  choose f hf using root
  exact ⟨f,fun x y eq => comp _ _ _ (hf x) (eq.symm ▸ hf y)⟩

theorem dilworth (V : Type*) [Finite V] [PartialOrder V] :
    ∃ S : Set V, IsAntichain (· ≤ ·) S ∧ ∃ f : V → Fin S.ncard,
      ∀ x y, f x = f y → x ≤ y ∨ y ≤ x := by
  obtain ⟨C,hc,l,r,hl,hr,he⟩ := konigEgervary (V := V) (W := V) (· < ·)
  let S := (Sum.elim id id '' C)ᶜ
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hxy h
    rcases hc x y (lt_of_le_of_ne h hxy) with u|u
    · exact hx ⟨_,u,rfl⟩
    · exact hy ⟨_,u,rfl⟩
  obtain ⟨f,hf⟩ := pathPartition l r hl he
  have hn : ((range r)ᶜ).ncard ≤ S.ncard := by
    unfold S
    rw [ncard_compl,ncard_compl,ncard_range_of_injective hr,Nat.card_fin]
    exact Nat.sub_le_sub_left ncard_image_le _
  let g : ↥((range r)ᶜ) ↪ Fin S.ncard :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb hn)
  exact ⟨S,ha,g ∘ f,fun x y eq => hf x y (g.injective eq)⟩

omit [Finite V] in
lemma chainAntichainBound {n : ℕ} {R : V → V → Prop} {S : Set V}
    (h : IsChain R S) (f : V → Fin n) (hf : ∀ x y, R x y → f x ≠ f y) : S.ncard ≤ n := by
  have hi : InjOn f S := by
    intro x hx y hy eq
    by_contra ne
    exact (h hx hy ne).elim (fun e => hf x y e eq) (fun e => hf y x e eq.symm)
  simpa using ncard_le_ncard_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi

omit [Finite V] in
lemma antichainChainBound [PartialOrder V] {n : ℕ} {S : Set V}
    (h : IsAntichain (· ≤ ·) S) (f : V → Fin n) (hf : ∀ x y, f x = f y → x ≤ y ∨ y ≤ x) :
    S.ncard ≤ n := by
  have hi : InjOn f S := by
    intro x hx y hy eq
    by_contra ne
    exact (hf x y eq).elim (h hx hy ne) (h hy hx (Ne.symm ne))
  simpa using ncard_le_ncard_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi

theorem mirsky (R : V → V → Prop) (hir : ∀ x, ¬R x x)
    (ht : ∀ x y z, R x y → R y z → R x z) :
    ∃ S, IsChain R S ∧ ∃ f : V → Fin S.ncard, ∀ x y, R x y → f x ≠ f y := by
  classical
  let P (x : V) := {s : Set V | IsChain R s ∧ x ∈ s ∧ ∀ z ∈ s, z = x ∨ R z x}
  have ex (x : V) : ∃ s ∈ P x, ∀ t ∈ P x, t.ncard ≤ s.ncard := by
    have h : (P x).Nonempty := ⟨{x},by simp [P]⟩
    obtain ⟨s,a,b⟩ := (P x).toFinite.exists_maximalFor ncard _ h
    exact ⟨s,a,fun t e => le_of_not_gt fun g => g.not_ge (b e g.le)⟩
  choose p hp hmax using ex
  obtain ⟨S,hS,hm⟩ := {s | IsChain R s}.toFinite.exists_maximalFor ncard _
    ⟨∅,by simp⟩
  have hle (x : V) : (p x).ncard ≤ S.ncard :=
    le_of_not_gt fun g => g.not_ge (hm (hp x).1 g.le)
  have pos (x : V) : 0 < (p x).ncard := (ncard_pos (p x).toFinite).mpr ⟨_,(hp x).2.1⟩
  refine ⟨S,hS,fun x => ⟨(p x).ncard - 1,by have := hle x; have := pos x; omega⟩,?_⟩
  intro x y e eq
  have h (z) (hz : z ∈ p x) : R z y := ((hp x).2.2 _ hz).elim
    (fun he => he.symm ▸ e) (fun r => ht z x y r e)
  have hy : y ∉ p x := fun hy => hir _ (h y hy)
  have hu : insert y (p x) ∈ P y := by
    refine ⟨(hp x).1.insert (fun z hz _ => .inr (h _ hz)),mem_insert _ _,?_⟩
    rintro z (rfl|hz)
    · exact .inl rfl
    · exact .inr (h z hz)
  have H := hmax y _ hu
  rw [ncard_insert_of_notMem hy] at H
  have he : (p x).ncard - 1 = (p y).ncard - 1 := congrArg Fin.val eq
  have := pos x
  omega

theorem monotoneSubsequence {α : Type*} [LinearOrder α] (r s : ℕ)
    (f : Fin (r*s+1) → α) :
    (∃ A : Set (Fin (r*s+1)), A.ncard = r + 1 ∧ MonotoneOn f A) ∨ (∃ B : Set (Fin (r*s+1)), B.ncard = s + 1 ∧ StrictAntiOn f B) := by
  classical
  let R := fun i j => i < j ∧ f i ≤ f j
  obtain ⟨S,hS,g,hg⟩ := mirsky R (fun i e => lt_irrefl i e.1)
    (fun _ _ _ u v => ⟨u.1.trans v.1,u.2.trans v.2⟩)
  by_cases hs : r + 1 ≤ S.ncard
  · obtain ⟨T,ht,-,hn⟩ := exists_subset_ncard_eq hs
    refine .inl ⟨T,hn,?_⟩
    intro i hi j hj hij
    rcases hij.eq_or_lt with rfl|e
    · exact le_rfl
    exact ((hS (ht hi) (ht hj) e.ne).resolve_right fun u => e.not_ge u.1.le).2
  let F (k) := Finset.univ.filter fun i => g i = k
  have large : ∃ k, s + 1 ≤ (F k).card := by
    by_contra! h
    have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => Nat.le_of_lt_succ (h k))
    unfold F at H
    rw [Finset.sum_card_fiberwise_eq_card_filter] at H
    simp at H
    have := Nat.mul_le_mul_right s (show S.ncard ≤ r by omega)
    omega
  obtain ⟨k,hk⟩ := large
  obtain ⟨B,hB,-,hb⟩ := exists_subset_ncard_eq (s := (↑(F k) : Set (Fin (r*s+1))))
    (show s+1 ≤ (↑(F k) : Set (Fin (r*s+1))).ncard by simpa using hk)
  refine .inr ⟨B,hb,?_⟩
  intro i hi j hj hij
  exact lt_of_not_ge fun h => hg _ _ ⟨hij,h⟩
    ((Finset.mem_filter.mp (hB hi)).2.trans (Finset.mem_filter.mp (hB hj)).2.symm)

end StructuralGraphsAndMatroidFlow
