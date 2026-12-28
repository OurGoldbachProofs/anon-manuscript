import ErdosHajnalBlockadesAndSixVertexSystems.EhbBCleanPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- A certificate for the clique number times the stability number on a vertex set. -/
def ProductAtLeast (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ X ⊆ S, ∃ Y ⊆ S, G.IsClique X ∧ Gᶜ.IsClique Y ∧ m ≤ X.card * Y.card

theorem product_mono {G : SimpleGraph V} {S T : Finset V} {m : ℕ}
    (h : ProductAtLeast G S m) (hst : S ⊆ T) : ProductAtLeast G T m := by
  obtain ⟨X,hx,Y,hy,e,f,b⟩ := h
  exact ⟨X,hx.trans hst,Y,hy.trans hst,e,f,b⟩

theorem product_compl_forward {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (h : ProductAtLeast G S m) : ProductAtLeast Gᶜ S m := by
  obtain ⟨X,hx,Y,hy,e,f,b⟩ := h
  exact ⟨Y,hy,X,hx,f,by rwa [compl_compl],by rwa [mul_comm]⟩

theorem product_compl {G : SimpleGraph V} {S : Finset V} {m : ℕ} :
    ProductAtLeast Gᶜ S m ↔ ProductAtLeast G S m :=
  ⟨fun h => by simpa only [compl_compl] using product_compl_forward h, product_compl_forward⟩

theorem product_one (G : SimpleGraph V) {S : Finset V} (h : 0 < S.card) :
    ProductAtLeast G S 1 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  have hx' : ({x} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hx
  refine ⟨_,hx',_,hx',?_,?_,by simp⟩ <;> simp [SimpleGraph.IsClique]

theorem product_bound [Finite V] {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (h : ProductAtLeast G S m) : m ≤ G.cliqueNum * G.indepNum := by
  obtain ⟨X,_,Y,_,e,f,b⟩ := h
  rw [← SimpleGraph.cliqueNum_compl]
  exact b.trans (Nat.mul_le_mul e.card_le_cliqueNum f.card_le_cliqueNum)

theorem product_to_hom [Finite V] {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (h : ProductAtLeast G S m) : m ≤ homNum G ^ 2 := by
  rw [homNum_eq, sq]
  exact (product_bound h).trans (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))

/-- Keep the larger clique. The two stable sets concatenate, even if the individual
clique sizes are very different. -/
theorem product_add {G : SimpleGraph V} {X₁ X₂ Y₁ Y₂ S : Finset V}
    (hx : X₁ ⊆ S) (hx' : X₂ ⊆ S) (hy : Y₁ ⊆ S) (hy' : Y₂ ⊆ S)
    (c : G.IsClique X₁) (c' : G.IsClique X₂) (s : Gᶜ.IsClique Y₁) (s' : Gᶜ.IsClique Y₂)
    (cross : FullCross Gᶜ Y₁ Y₂) {a b : ℕ}
    (ha : a ≤ X₁.card * Y₁.card) (hb : b ≤ X₂.card * Y₂.card) :
    ProductAtLeast G S (a + b) := by
  classical
  obtain ⟨Z,hz,hc,hm⟩ : ∃ Z ⊆ S, G.IsClique Z ∧ Z.card = max X₁.card X₂.card := by
    rcases le_total X₁.card X₂.card with h|h
    · exact ⟨X₂,hx',c',(max_eq_right h).symm⟩
    · exact ⟨X₁,hx,c,(max_eq_left h).symm⟩
  refine ⟨Z,hz,_,Finset.union_subset hy hy',hc,fullCross_union cross s s',?_⟩
  rw [Finset.card_union_of_disjoint (fullCross_disjoint cross), hm, mul_add]
  exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    (hb.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

/-- One doubling step of the classical Erdős–Hajnal argument. -/
theorem product_double {G : SimpleGraph V} {S A B : Finset V} {r q m : ℕ}
    (ha : A ⊆ S) (hb : B ⊆ S) (hA : q ≤ A.card) (hB : r*q ≤ B.card)
    (sp : SparseRows G A B r) (hq : 0 < q) (hm : 0 < m) (hr : 4*m ≤ r)
    (ih : ∀ T ⊆ S, q ≤ T.card → ProductAtLeast G T m) :
    ProductAtLeast G S (m*2) := by
  obtain ⟨X,hx,Y,hy,e,f,b⟩ := ih A ha hA
  by_cases h : m*2 ≤ Y.card
  · have hX : 0 < X.card := Nat.pos_of_mul_pos_right (hm.trans_le b)
    exact ⟨X,hx.trans ha,Y,hy.trans ha,e,f,h.trans (Nat.le_mul_of_pos_left _ hX)⟩
  obtain ⟨C,hc,hC,hcross⟩ := clean_pair sp hy hq (by omega) hB
  obtain ⟨X',hx',Y',hy',e',f',b'⟩ := ih C (hc.trans hb) hC
  rw [mul_two]
  exact product_add (hx.trans ha) (hx'.trans (hc.trans hb))
    (hy.trans ha) (hy'.trans (hc.trans hb)) e e' f f' (fun _ i _ j => hcross _ i _ (hy' j)) b b'

end Ehb
