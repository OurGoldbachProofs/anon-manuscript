module

public import HadwigerSevenColoringAndMinorSystems.HscReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G : SimpleGraph V} {t s k : ℕ}

/-- The alternating edges in a bag need only span it. Extra edges may be ignored. -/
structure OddClique (G : SimpleGraph V) (t : ℕ) where
  bag : Fin t → Finset V
  shade : V → Bool
  inhabited : ∀ i, (bag i).Nonempty
  unique : ∀ {i j x}, x ∈ bag i → x ∈ bag j → i = j
  spans : ∀ i, Linked (fun x y => G.Adj x y ∧ shade x ≠ shade y) (bag i : Set V)
  contact : ∀ {i j}, i ≠ j → ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y ∧ shade x = shade y

def Pairing (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ f : Fin s × Bool → V, Function.Injective f ∧
    ∀ i j, i ≠ j → ∃ b, G.Adj (f (i,b)) (f (j,b))

theorem odd_to_ordinary (M : OddClique G t) : IsMinor (⊤ : SimpleGraph (Fin t)) G := by
  refine ⟨⟨fun i => ↑(M.bag i), M.inhabited, ?_, fun a b => M.unique a b, ?_⟩⟩
  · intro i P step
    exact M.spans i P (fun x hx y hy h => step x hx y hy h.1)
  intro i j e
  obtain ⟨x, hx, y, hy, xy, _⟩ := M.contact e.ne
  exact ⟨x,hx,y,hy,xy⟩

theorem shade_unique (M : OddClique G t) {i : Fin t} (small : (M.bag i).card ≤ 2)
    {x y : V} (hx : x ∈ M.bag i) (hy : y ∈ M.bag i) (same : M.shade x = M.shade y) :
    x = y := by
  classical
  by_contra ne
  have sub : ({x,y} : Finset V) ⊆ M.bag i := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have eq := Finset.eq_of_subset_of_card_le sub ((Finset.card_pair ne).symm ▸ small)
  have flat : ∀ a ∈ M.bag i, M.shade a = M.shade y := by
    intro a ha
    rw [← eq] at ha
    rcases Finset.mem_insert.mp ha with h | h
    · exact h.symm ▸ same
    rw [Finset.mem_singleton.mp h]
  have yx := M.spans i (fun a => x = a)
    (fun a ha b hb e _ => (e.2 ((flat a ha).trans (flat b hb).symm)).elim) x hx y hy rfl
  exact ne yx

theorem fill_slots {A : Type} [Fintype A] [Fintype V] (size : Fintype.card A ≤ Fintype.card V)
    (R : A → V → Prop) (single : ∀ i x y, R i x → R i y → x = y)
    (separate : ∀ i j x, R i x → R j x → i = j) :
    ∃ f : A → V, Function.Injective f ∧ ∀ i x, R i x → f i = x := by
  classical
  let p := fun i => ∃ x, R i x
  have picks : ∀ i : Subtype p, ∃ x, R i.val x := fun i => i.property
  choose g hg using picks
  have inj : Function.Injective g := by
    intro i j e
    exact Subtype.ext (separate _ _ _ (hg i) (e.symm ▸ hg j))
  let used := Finset.univ.image g
  have free : Fintype.card {i // ¬p i} ≤ Fintype.card ↥usedᶜ := by
    have cnt : used.card = Fintype.card (Subtype p) := by
      rw [show used = _ from rfl, Finset.card_image_of_injective _ inj, Finset.card_univ]
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl, cnt]
    exact Nat.sub_le_sub_right size _
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le free
  let f := fun i => if hi : p i then g ⟨i,hi⟩ else (h ⟨i,hi⟩).val
  have apart : ∀ a b, g a ≠ (h b).val := by
    intro a b eq
    exact Finset.mem_compl.mp (h b).property (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, eq⟩)
  refine ⟨f, ?_, ?_⟩
  · intro i j e
    by_cases a : p i <;> by_cases b : p j <;> simp only [f, a, b, ↓reduceDIte] at e
    · exact congrArg Subtype.val (inj e)
    · exact (apart _ _ e).elim
    · exact (apart _ _ e.symm).elim
    exact congrArg Subtype.val (h.injective (Subtype.ext e))
  intro i x r
  have a : p i := ⟨x, r⟩
  exact (dite_eq_left a).trans (single i _ x (hg ⟨i,a⟩) r)

theorem mixed_pairing [Fintype V] (M : OddClique G t) (space : 2*s ≤ Fintype.card V)
    (e : Fin s ↪ Fin t) (small : ∀ i, (M.bag (e i)).card ≤ 2) : Pairing G s := by
  let R := fun (j : Fin s × Bool) x => x ∈ M.bag (e j.1) ∧ M.shade x = j.2
  have cap : Fintype.card (Fin s × Bool) ≤ Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  have unique : ∀ i x y, R i x → R i y → x = y :=
    fun i _ _ a b => shade_unique M (small i.1) a.1 b.1 (a.2.trans b.2.symm)
  have dis : ∀ i j x, R i x → R j x → i = j :=
    fun _ _ _ a b => Prod.ext (e.injective (M.unique a.1 b.1)) (a.2.symm.trans b.2)
  obtain ⟨f, inj, agrees⟩ := fill_slots cap R unique dis
  refine ⟨f, inj, ?_⟩
  intro i j ne
  obtain ⟨x, hx, y, hy, xy, equal⟩ := M.contact (e.injective.ne ne)
  refine ⟨M.shade x, ?_⟩
  rw [agrees (i, M.shade x) x ⟨hx, rfl⟩, agrees (j, M.shade x) y ⟨hy, equal.symm⟩]
  exact xy

theorem odd_obstruction [Fintype V] (M : OddClique G t) (space : 2*s ≤ Fintype.card V)
    (no : ¬Pairing G s) : 3*t + 2 ≤ Fintype.card V + 2*s := by
  classical
  let a := Finset.univ.filter fun i => (M.bag i).card ≤ 2
  have few : a.card < s := by
    by_contra! h
    have size : Fintype.card (Fin s) ≤ Fintype.card ↥a := by simpa using h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    exact no (mixed_pairing M space (e.trans ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i => (Finset.mem_filter.mp (e i).property).2))
  have dis : (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint M.bag := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun _ hx hy => ne (M.unique hx hy)
  have bound := Finset.card_le_univ (Finset.univ.biUnion M.bag)
  rw [Finset.card_biUnion dis] at bound
  have localCost : ∀ i ∈ (Finset.univ : Finset (Fin t)),
      3 ≤ (M.bag i).card + (if (M.bag i).card ≤ 2 then 1 else 0) * 2 := by
    intro i _
    have := Finset.card_pos.mpr (M.inhabited i)
    split <;> omega
  have cost := Finset.sum_le_sum localCost
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.card_filter] at cost
  unfold a at few
  omega

theorem alpha_two_floor [Fintype V] (h : G.Colorable k)
    (alpha : ∀ I : Finset V, Stable G I → I.card ≤ 2) : Fintype.card V ≤ 2*k := by
  obtain ⟨c⟩ := h
  have cover := Finset.card_eq_sum_card_fiberwise
    (f := fun x => c x) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have small : ∀ i ∈ (Finset.univ : Finset (Fin k)), (Finset.univ.filter fun x => c x = i).card ≤ 2 := by
    intro i _
    apply alpha
    intro x hx y hy e
    exact c.valid e ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have l := Finset.sum_le_sum small
  rw [← cover, Finset.card_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at l
  omega

theorem pairing_transfer [Fintype V] (space : 2*s ≤ Fintype.card V)
    (threshold : Fintype.card V + 2*s < 3*t + 2) (no : ¬Pairing G s)
    (alpha : ∀ I : Finset V, Stable G I → I.card ≤ 2) :
    (¬Nonempty (OddClique G t)) ∧ (∀ k, G.Colorable k → Fintype.card V ≤ 2*k) :=
  ⟨fun ⟨M⟩ => Nat.not_le_of_lt threshold (odd_obstruction M space no), fun _ h => alpha_two_floor h alpha⟩


theorem bipartite_no_odd_three (p : V → Bool) (proper : ∀ {x y}, G.Adj x y → p x ≠ p y) :
    ¬ Nonempty (OddClique G 3) := by
  rintro ⟨M⟩
  choose a ha using M.inhabited
  let phase := fun x => p x == M.shade x
  have step : ∀ x y, p x ≠ p y → M.shade x ≠ M.shade y → phase x = phase y := by
    intro x y h k
    unfold phase
    rw [Bool.eq_not_of_ne h, Bool.eq_not_of_ne k]
    cases p y <;> cases M.shade y <;> rfl
  have constant : ∀ i x, x ∈ M.bag i → phase (a i) = phase x := by
    intro i x hx
    exact M.spans i (fun z => phase (a i) = phase z)
      (fun u _ v _ e b => b.trans (step u v (proper e.1) e.2)) _ (ha i) _ hx rfl
  have inj : Function.Injective (fun i => phase (a i)) := by
    intro i j eq
    by_contra ne
    obtain ⟨x, hx, y, hy, e, same⟩ := M.contact ne
    have diff := proper e
    have b := ((constant i x hx).symm.trans eq).trans (constant j y hy)
    unfold phase at b
    rw [same, Bool.eq_not_of_ne diff] at b
    have clash : ∀ i j : Bool, ((!i) == j) ≠ (i == j) := by decide
    exact clash _ _ b
  have bad := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin, Fintype.card_bool] at bad
  omega

def square : SimpleGraph (Bool × Bool) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def squash (x : Bool × Bool) : Fin 3 :=
  if x.2 then (if x.1 then 1 else 2) else 0

theorem square_separates :
    IsMinor (⊤ : SimpleGraph (Fin 3)) square ∧ ¬ Nonempty (OddClique square 3) := by
  refine ⟨?_, bipartite_no_odd_three Prod.fst (fun h => h)⟩
  let r : Fin 3 → Bool × Bool := fun i => if i = 0 then (false,false) else (i = 1, true)
  have sec : ∀ i, squash (r i) = i := by decide
  have edge : ∀ x, x = r (squash x) ∨ (r (squash x)).1 ≠ x.1 := by decide
  have cover : ∀ i j : Fin 3, i ≠ j →
      ∃ x y, squash x = i ∧ squash y = j ∧ x.1 ≠ y.1 := by decide
  have linked : ∀ i, Linked square.Adj {x | squash x = i} := by
    intro i P step x hx y hy px
    have root : r i ∈ {z | squash z = i} := sec i
    have a := edge x
    have b := edge y
    rw [show squash x = i from hx] at a
    rw [show squash y = i from hy] at b
    have pc : P (r i) := a.elim (fun e => e ▸ px) (fun e => step x hx _ root e.symm px)
    exact b.elim (fun e => e.symm ▸ pc) (fun e => step _ root y hy e pc)
  apply minor_trans _ (contraction_minor squash (fun i => ⟨r i, sec i⟩) linked)
  exact subgraph_minor id Function.injective_id (fun {i j} h => ⟨h.ne, cover i j h.ne⟩)

end HadwigerSevenColoringAndMinorSystems
