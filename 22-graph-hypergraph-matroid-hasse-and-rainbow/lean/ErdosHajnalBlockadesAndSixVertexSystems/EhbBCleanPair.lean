import ErdosHajnalBlockadesAndSixVertexSystems.EhbBEmbedding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- All cross-edges, including the implicit disjointness of the two shores. -/
def FullCross (F : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, F.Adj x y

theorem fullCross_disjoint {F : SimpleGraph V} {A B : Finset V}
    (h : FullCross F A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ ha hb => (h _ ha _ hb).ne rfl

theorem fullCross_reverse {F : SimpleGraph V} {A B : Finset V}
    (h : FullCross F A B) : FullCross F B A :=
  fun _ hb _ ha => (h _ ha _ hb).symm

theorem fullCross_union [DecidableEq V] {F : SimpleGraph V} {A B : Finset V}
    (h : FullCross F A B) (ha : F.IsClique A) (hb : F.IsClique B) :
    F.IsClique (A ∪ B : Finset V) := by
  change ((↑(A ∪ B : Finset V)) : Set V).Pairwise F.Adj
  rw [Finset.coe_union]
  exact Set.pairwise_union.mpr ⟨ha,hb,fun _ hx _ hy _ => ⟨h _ hx _ hy, (h _ hx _ hy).symm⟩⟩

/-- Budget for removing the rows and their centers. -/
theorem clean_budget {q r n k : ℕ} (hq : 0 < q) (hr : 2 * k < r) (hn : r * q ≤ n) :
    k + k * (n / r) + q ≤ n := by
  have hr' : 0 < r := by omega
  have hq' : q ≤ n / r := (Nat.le_div_iff_mul_le hr').mpr (by rwa [mul_comm])
  have hk : k ≤ k * (n / r) := Nat.le_mul_of_pos_right k (hq.trans_le hq')
  calc
    k + k * (n / r) + q ≤ (2*k+1) * (n/r) := by
      rw [add_mul, one_mul, mul_assoc]
      omega
    _ ≤ r * (n/r) := Nat.mul_le_mul_right _ hr
    _ ≤ n := Nat.mul_div_le _ _

/-- A small arbitrary part of the first shore can be cleaned against a large
part of the second. Deleting the centers also handles overlapping shores. -/
theorem clean_pair {A B X : Finset V} {F : SimpleGraph V} {q r : ℕ}
    (h : SparseRows F A B r) (hx : X ⊆ A) (hq : 0 < q)
    (hr : 2 * X.card < r) (hb : r * q ≤ B.card) :
    ∃ Y ⊆ B, q ≤ Y.card ∧ FullCross Fᶜ X Y := by
  classical
  let W := X.biUnion (fun x => rowIn F x B)
  have hw : W.card ≤ X.card * (B.card / r) := by
    apply Finset.card_biUnion_le_card_mul
    intro x hX
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact (h x (hx hX)).le)
  refine ⟨B \ (X ∪ W), Finset.sdiff_subset, ?_, ?_⟩
  · have hu := Finset.card_union_le X W
    have hd := Finset.card_le_card_sdiff_add_card (s := B) (t := X ∪ W)
    have hc := clean_budget hq hr hb
    omega
  · intro x hX y hY
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hY
    rw [SimpleGraph.compl_adj]
    constructor
    · rintro rfl
      exact hn (Finset.mem_union_left _ hX)
    · intro e
      exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x,hX,rowIn_spec.mpr ⟨hy,e⟩⟩))

/-- A polynomial-sized pure pair forced without invoking a regularity lemma. -/
theorem free_pure_pair [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {S : Finset V} {r q : ℕ}
    (hr : Fintype.card U < r) (hq : 0 < q) (hrq : 2 * q < r)
    (hs : r ^ Fintype.card U * q ≤ S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.card = q ∧ B.card = q ∧
      (FullCross G A B ∨ FullCross Gᶜ A B) := by
  obtain ⟨F,hF,C,hc,D,hd,hC,hD,h⟩ := sparse_rows_of_free hf hr hq hs
  obtain ⟨A,ha,ha'⟩ := Finset.exists_subset_card_eq hC
  obtain ⟨T,ht,hT,ht'⟩ := clean_pair h ha hq (by rwa [ha']) hD
  obtain ⟨B,hb,hb'⟩ := Finset.exists_subset_card_eq hT
  have e : FullCross Fᶜ A B := fun _ hx _ hy => ht' _ hx _ (hb hy)
  refine ⟨A,ha.trans hc,B,hb.trans (ht.trans hd),ha',hb',?_⟩
  rcases hF with rfl | rfl
  · exact Or.inr e
  · exact Or.inl (by rwa [compl_compl] at e)

end Ehb
