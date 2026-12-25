import NumberFieldTwoTorsion.Minors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsionV2
open NumberFieldTwoTorsion Universal.Graph
open scoped Classical

variable {ι Λ : Type} [Fintype Λ]

/-- A sufficient condition for a common label. The exceptional sets need not be disjoint. -/
theorem common [Fintype ι] (bad : ι → Finset Λ)
    (budget : ∑ i, (bad i).card < Fintype.card Λ) :
    ∃ l : Λ, ∀ i, l ∉ bad i := by
  by_contra! h
  have ht : Finset.univ ⊆ Finset.univ.biUnion bad := by
    intro x _
    obtain ⟨i,hi⟩ := h x
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hc := Finset.card_le_card ht
  rw [Finset.card_univ] at hc
  exact (not_lt_of_ge (hc.trans Finset.card_biUnion_le)) budget

/-- Exact gluing of disjoint private switches. -/
theorem glue {P : Type} {k : ι → ℕ} (place : ∀ i, Fin (k i) → P)
    (disjoint : Function.Injective (fun a : Σ i, Fin (k i) => place a.1 a.2))
    (choice : ∀ i, Fin (k i) → Bit) :
    ∃ z : P → Bit, ∀ i j, z (place i j) = choice i j := by
  let f : (Σ i, Fin (k i)) → P := fun a => place a.1 a.2
  let g : (Σ i, Fin (k i)) → Bit := fun a => choice a.1 a.2
  exact ⟨Function.extend f g (fun _ => 0), fun i j =>
    disjoint.extend_apply g (fun _ => 0) ⟨i,j⟩⟩

structure Test (k b m : ℕ) where
  W : Mat k k
  e : Fin k → Bit
  s : Fin k → Bit
  C : Fin k → V Bit ≃ₗ[Bit] V Bit
  H : Mat b b
  P : Mat b k
  F : Mat k m
  U : Mat b m
  S : Mat m k
  T : Submodule Bit (Columns b)

namespace Test
variable {k b m : ℕ} (D : Test k b m)

def admissible : Prop :=
  (∀ i a d, pair (D.C i a) (D.C i d) = pair a d) ∧
  Reciprocal (D.W + D.F * D.S) D.e D.H (D.P + D.U * D.S) ∧ Isotropic D.H D.T ∧
  (∀ v c, loc D.P v + loc D.U c ∈ D.T → c = loc D.S v)

def passes (z : Fin k → Bit) : Prop :=
  ∀ v c, loc D.P v + loc D.U c ∈ D.T →
    (∀ i, D.C i (loc D.W v i + loc D.F c i) =
      (A (D.s i) (D.e i) (z i)).mulVec (D.C i (v i))) → v = 0 ∧ c = 0

theorem solve (h : D.admissible) : ∃ z, D.passes z :=
  selectWithUnits D.W D.e D.s D.C D.H D.P D.F D.U D.S h.1 h.2.1 D.T h.2.2.1 h.2.2.2

end Test

theorem simultaneous [Fintype ι] {k b m : ι → ℕ} {P : Type}
    (place : ∀ i, Fin (k i) → P)
    (disjoint : Function.Injective (fun a : Σ i, Fin (k i) => place a.1 a.2))
    (D : ∀ i, Λ → Test (k i) (b i) (m i)) (bad : ι → Finset Λ)
    (valid : ∀ i l, l ∉ bad i → (D i l).admissible)
    (budget : ∑ i, (bad i).card < Fintype.card Λ) :
    ∃ (l : Λ) (z : P → Bit), ∀ i, l ∉ bad i ∧ (D i l).passes (z ∘ place i) := by
  obtain ⟨l,hl⟩ := common bad budget
  choose c hc using fun i => (D i l).solve (valid i l (hl i))
  obtain ⟨z,hz⟩ := glue place disjoint c
  exact ⟨l,z,fun i => ⟨hl i, by rw [show z ∘ place i = c i from funext (hz i)]; exact hc i⟩⟩

open NumberFieldTwoTorsion.Minors

section
variable {K X : Type} [Field K] [CharP K 2] [AddCommGroup X] [Module K X]

/-- A four-label replacement can be combined with an arbitrary number of other
tests whose total number of failures, on the surviving labels, is controlled. -/
theorem replace_tuple [Fintype ι] (S : ι → Submodule K X) (a b f g w : ι → Form K X)
    (x y : ι → X) (t : ι → K) (R : ι → Λ → Form K X × Form K X)
    (hs : ∀ i, Separates (S i) (f i) (g i))
    (hn : ∀ i, x i ∈ S i ∧ y i ∈ S i ∧ f i (x i) = 1 ∧ f i (y i) = 0 ∧
      g i (x i) = 0 ∧ g i (y i) = 1)
    (bad : ι → Finset Λ)
    (cover : ∀ i l, l ∉ bad i →
      let n := w i + g i + t i • f i
      ∀ p ∈ [(a i,w i),(a i + f i,w i),(b i,n),(b i + f i,n)],
        Separates (S i) p.1 p.2 → Separates (S i) (R i l).1 (R i l).2)
    (budget : ∑ i, (bad i).card < Fintype.card Λ) :
    ∃ l, ∀ i, Separates (S i) (R i l).1 (R i l).2 := by
  obtain ⟨l,hl⟩ := common bad budget
  refine ⟨l,fun i => ?_⟩
  obtain ⟨hx,hy,h1,h2,h3,h4⟩ := hn i
  have h := replace_pair (S i) (f i) (g i) (x i) (y i) (hs i)
    hx hy h1 h2 h3 h4 (a i) (b i) (w i) (t i)
  let n := w i + g i + t i • f i
  have v := cover i l (hl i)
  rcases h with h|h|h|h
  · exact v (a i,w i) (by simp) h
  · exact v (a i+f i,w i) (by simp) h
  · exact v (b i,n) (by simp [n]) h
  · exact v (b i+f i,n) (by simp [n]) h

end

/-- The equality case on a 32-element set. One menu omits a whole fibre,
while no minimal menu contains a whole fibre. -/
theorem half_with_fibre (A B : Finset Λ) (n : ℕ) (size : Fintype.card Λ = n+n)
    (ha : n ≤ A.card) (hb : n ≤ B.card)
    (edge : A.card = n → B.card = n → ∃ F : Finset Λ, Disjoint A F ∧ ¬ F ⊆ B) :
    ∃ x, x ∈ A ∧ x ∈ B := by
  by_contra! h
  have hd : Disjoint A B := Finset.disjoint_left.mpr h
  have hc := Finset.card_union_of_disjoint hd
  have ht := Finset.card_le_univ (A ∪ B)
  obtain ⟨F,hf,hb'⟩ := edge (by omega) (by omega)
  have he := Finset.eq_univ_of_card (s := A ∪ B) (by omega)
  apply hb'
  intro x hx
  have hm : x ∈ A ∪ B := by rw [he]; simp
  exact (Finset.mem_union.mp hm).resolve_left fun ha' => Finset.disjoint_left.mp hf ha' hx

end NumberFieldTwoTorsionV2
