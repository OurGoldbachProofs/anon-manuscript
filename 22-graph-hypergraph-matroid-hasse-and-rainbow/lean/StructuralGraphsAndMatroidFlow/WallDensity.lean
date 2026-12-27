module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open SimpleGraph Finset
variable {V : Type*}

def TriangleFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → ¬ G.Adj x z

lemma fiveNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, 2 * Fintype.card V < 5 * G.degree v) (a b c d e : V) :
    ∃ v, 2 < (if G.Adj a v then 1 else 0) + (if G.Adj b v then 1 else 0) +
      (if G.Adj c v then 1 else 0) + (if G.Adj d v then 1 else 0) +
      (if G.Adj e v then 1 else 0) := by
  have row (x : V) : (∑ v, if G.Adj x v then 1 else 0) = G.degree x := by
    rw [← card_filter, ← card_neighborFinset_eq_degree]
    congr 1
    ext
    simp
  by_contra! h
  have H := sum_le_sum (s := univ) (fun v _ => h v)
  simp only [sum_add_distrib, row, sum_const, card_univ, smul_eq_mul] at H
  linarith [hd a, hd b, hd c, hd d, hd e]

theorem andrasfaiErdosSos [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ht : TriangleFree G)
    (hd : ∀ v, 2 * Fintype.card V < 5 * G.degree v) : G.IsBipartite := by
  classical
  let x := Classical.arbitrary V
  let P := fun y => ∃ u, G.Adj x u ∧ G.Adj y u
  have ban {a b v : V} (hab : G.Adj a b) (ha : G.Adj a v) (hb : G.Adj b v) :=
    ht hab hb ha
  refine ⟨Coloring.mk (fun y => if P y then (0 : Fin 2) else 1) ?_⟩
  intro y z hyz
  dsimp
  split <;> split
  · rename_i hy hz
    obtain ⟨a, hxa, hya⟩ := hy
    obtain ⟨b, hxb, hzb⟩ := hz
    obtain ⟨v, hv⟩ := fiveNeighbors G hd y a x b z
    have h1 := @ban y a v hya
    have h2 := @ban x a v hxa
    have h3 := @ban x b v hxb
    have h4 := @ban z b v hzb
    have h5 := @ban y z v hyz
    grind
  · decide
  · decide
  · rename_i hy hz
    obtain ⟨v, hv⟩ := fiveNeighbors G hd x x y y z
    have h1 := @ban y z v hyz
    have h2 : G.Adj x v → ¬G.Adj y v := fun p q => hy ⟨v,p,q⟩
    have h3 : G.Adj x v → ¬G.Adj z v := fun p q => hz ⟨v,p,q⟩
    grind

def pentagon (t : ℕ) : SimpleGraph (Fin 5 × Fin t) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun a => by simp⟩

instance (t : ℕ) : DecidableRel (pentagon t).Adj := by
  unfold pentagon
  intro a b
  change Decidable (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
  infer_instance

theorem pentagonWall (t : ℕ) (h : 0 < t) :
    TriangleFree (pentagon t) ∧ (∀ v, (pentagon t).degree v = 2 * t) ∧
    Fintype.card (Fin 5 × Fin t) = 5 * t ∧ ¬ (pentagon t).IsBipartite := by
  refine ⟨?_, ?_, by simp, ?_⟩
  · have H : ∀ x y z : Fin 5, (x+1=y ∨ y+1=x) → (y+1=z ∨ z+1=y) →
        ¬(x+1=z ∨ z+1=x) := by decide
    exact fun x y z => H x.1 y.1 z.1
  · intro v
    have he : (pentagon t).neighborFinset v =
        (univ.filter fun i : Fin 5 => v.1 + 1 = i ∨ i + 1 = v.1) ×ˢ (univ : Finset (Fin t)) := by
      ext w
      rw [mem_neighborFinset]
      simp [pentagon]
    have H : ∀ x : Fin 5, (univ.filter fun i => x + 1 = i ∨ i + 1 = x).card = 2 := by decide
    rw [← card_neighborFinset_eq_degree, he, card_product, H, card_univ, Fintype.card_fin]
  · rintro ⟨f⟩
    let p (i : Fin 5) : Fin 5 × Fin t := (i, ⟨0,h⟩)
    have step (i : Fin 5) : f (p i) ≠ f (p (i+1)) := f.valid (Or.inl rfl)
    have a := step 0
    have b := step 1
    have c := step 2
    have d := step 3
    have e := step 4
    norm_num at a b c d e
    omega

end StructuralGraphsAndMatroidFlow
