module

public import StructuralGraphsAndMatroidFlow.FlowMenger

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Set
namespace Paths
variable {V E : Type*} {R : V → V → Prop} {A B U : Set V} {a b : V}

/-- A path with its exact support, extended only by fresh vertices. -/
inductive Simple (R : V → V → Prop) (a : V) : V → Set V → Prop
  | one : Simple R a a {a}
  | snoc {x y : V} {T : Set V} (p : Simple R a x T) (e : R x y) (h : y ∉ T) :
      Simple R a y (insert y T)

lemma Simple.prefixOf {T : Set V} (p : Simple R a b T) (z : V) (h : z ∈ T) :
    ∃ W ⊆ T, Simple R a z W := by
  induction p with
  | one =>
    obtain rfl := mem_singleton_iff.mp h
    exact ⟨_,Subset.rfl,.one⟩
  | @snoc x y T p e hy ih =>
    rcases h with rfl|h
    · exact ⟨_,Subset.rfl,p.snoc e hy⟩
    obtain ⟨W,s,q⟩ := ih h
    exact ⟨W,s.trans (subset_insert _ _),q⟩

lemma Walk.simple (p : Walk R U a b) : ∃ T ⊆ U, Simple R a b T := by
  induction p with
  | stay h => exact ⟨_,singleton_subset_iff.mpr h,.one⟩
  | @step x y _ e h ih =>
    obtain ⟨T,s,q⟩ := ih
    by_cases hy : y ∈ T
    · obtain ⟨W,w,r⟩ := q.prefixOf y hy
      exact ⟨W,w.trans s,r⟩
    · exact ⟨_,insert_subset h s,q.snoc e hy⟩

lemma Simple.walk {T : Set V} (p : Simple R a b T) : Walk R T a b := by
  induction p with
  | one => exact .stay rfl
  | snoc _ e _ ih => exact (ih.mono (fun _ _ => id) (subset_insert _ _)).step e (mem_insert _ _)

theorem disjointPaths [Finite V] (R : V → V → Prop) (A B : Set V) :
    ∃ C, Blocks R A B C ∧ ∃ p : Fin C.ncard → Set V,
      (∀ i, ∃ a ∈ A, ∃ b ∈ B, Simple R a b (p i)) ∧
      ∀ i j z, z ∈ p i → z ∈ p j → i = j := by
  obtain ⟨C,h,p,hp,d⟩ := vertexMenger R A B
  choose a ha b hb q using hp
  choose f hf hsf using fun i => (q i).simple
  exact ⟨C,h,f,fun i => ⟨_,ha i,_,hb i,hsf i⟩,fun i j z u v => d _ _ z (hf i u) (hf j v)⟩

/-- Traversal of edges specified by an incidence relation. -/
inductive Travel (I : E → V → Prop) (U : Set E) (s : V) : V → Prop
  | stop : Travel I U s s
  | via {x y : V} {e : E} (p : Travel I U s x) (he : e ∈ U) (hx : I e x) (hy : I e y) :
      Travel I U s y

variable {I : E → V → Prop} {s t : V} {T : Set E}

def line (I : E → V → Prop) (e f : E) : Prop := ∃ x, I e x ∧ I f x

theorem lineReduction (hne : s ≠ t) :
    Travel I T s t ↔ Link (line I) {e | I e s} {e | I e t} T := by
  constructor
  · intro p
    induction p with
    | stop => exact (hne rfl).elim
    | @via x y e p he hx hy ih =>
      by_cases h : s = x
      · subst x; exact ⟨e,hx,e,hy,.stay he⟩
      obtain ⟨a,ha,b,hb,q⟩ := ih h
      exact ⟨a,ha,e,hy,q.step ⟨x,hb,hx⟩ he⟩
  · rintro ⟨a,ha,b,hb,q⟩
    have aux : ∀ z, I b z → Travel I T s z := by
      clear hb
      induction q with
      | stay h => exact fun _ hz => .via .stop h ha hz
      | step _ e h ih =>
        obtain ⟨x,hx,hy⟩ := e
        exact fun _ hz => .via (ih _ hx) h hy hz
    exact aux t hb

def EdgePack (I : E → V → Prop) (s t : V) (n : ℕ) : Prop :=
  ∃ p : Fin n → Set E, (∀ i, Travel I (p i) s t) ∧ ∀ i j e, e ∈ p i → e ∈ p j → i = j

def EdgeCut (I : E → V → Prop) (s t : V) (D : Set E) : Prop := ¬ Travel I Dᶜ s t

lemma edgeBound [Finite E] {D : Set E} {n : ℕ} (hne : s ≠ t)
    (hp : EdgePack I s t n) (hc : EdgeCut I s t D) : n ≤ D.ncard := by
  obtain ⟨p,h,d⟩ := hp
  apply pack_bound (R := line I) (A := {e | I e s}) (B := {e | I e t})
    ⟨p,fun i => (lineReduction hne).mp (h i),d⟩
  rintro U ⟨a,ha,b,hb,q⟩
  by_contra! hz
  exact hc ((lineReduction hne).mpr ⟨a,ha,b,hb,q.mono (fun _ _ => id)
    (fun e he hD => hz e hD he)⟩)

theorem edgeMenger [Finite E] (I : E → V → Prop) (hne : s ≠ t) :
    ∃ D, EdgeCut I s t D ∧ EdgePack I s t D.ncard := by
  obtain ⟨D,h,p,hp,d⟩ := vertexMenger (line I) {e | I e s} {e | I e t}
  refine ⟨D,?_,p,fun i => (lineReduction hne).mpr (hp i),d⟩
  intro q
  obtain ⟨e,he,hn⟩ := h ((lineReduction hne).mp q)
  exact hn he

theorem adjacentBoundary :
    (∀ S : Set Bool, Blocks (· ≠ ·) {false} {true} S → false ∈ S ∨ true ∈ S) ∧
      EdgeCut (fun (_ : Unit) (_ : Bool) => True) false true univ ∧
      EdgePack (fun (_ : Unit) (_ : Bool) => True) false true 1 := by
  refine ⟨?_,?_,fun _ => univ,fun _ => .via .stop (mem_univ ()) trivial trivial,
    fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · intro S h
    obtain ⟨z,hz,_⟩ := h (U := univ) ⟨false,rfl,true,rfl,
      .step (.stay (mem_univ _)) (by decide) (mem_univ _)⟩
    cases z
    · exact Or.inl hz
    · exact Or.inr hz
  · intro p
    obtain ⟨_,_,_,_,q⟩ := (lineReduction (by decide : false ≠ true)).mp p
    exact q.last (mem_univ _)

end Paths

end StructuralGraphsAndMatroidFlow
