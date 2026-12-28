import ErdosHajnalBlockadesAndSixVertexSystems.EhbBCleanPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- No two anticomplete shores at the indicated scale. -/
def Cohesive (G : SimpleGraph V) (S : Finset V) (t : ℕ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, t ≤ A.card → t ≤ B.card → ¬ FullCross Gᶜ A B

/-- Every proper nonempty piece has an edge to its complement inside S. -/
def CutConnected (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, A.Nonempty → (∃ x ∈ S, x ∉ A) →
    ∃ x ∈ S, x ∉ A ∧ ∃ y ∈ A, G.Adj x y

theorem cohesive_mono {G : SimpleGraph V} {A S : Finset V} {t : ℕ}
    (h : Cohesive G S t) (ha : A ⊆ S) : Cohesive G A t :=
  fun _ h₁ _ h₂ => h _ (h₁.trans ha) _ (h₂.trans ha)

/-- Enlarge a separated set by a piece of its complement with no edges to
the rest. -/
theorem separated_grow [DecidableEq V] {G : SimpleGraph V} {D A S : Finset V}
    (hd : FullCross Gᶜ D (S \ D)) (ha : FullCross Gᶜ A ((S \ D) \ A)) :
    FullCross Gᶜ (D ∪ A) (S \ (D ∪ A)) := by
  intro x hx y hy
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hy
  have hy' : y ∈ S \ D := Finset.mem_sdiff.mpr ⟨hs,fun h => hn (Finset.mem_union_left _ h)⟩
  rcases Finset.mem_union.mp hx with h|h
  · exact hd _ h _ hy'
  · exact ha _ h _ (Finset.mem_sdiff.mpr ⟨hy',fun h' => hn (Finset.mem_union_right _ h')⟩)

/-- Maximize the part cut off from S while it has fewer than t vertices. If
the remainder splits, the larger piece has order at least t and its complement
must still have order below t, contradicting maximality. -/
theorem cohesive_giant [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {t : ℕ}
    (h : Cohesive G S t) (ht : 0 < t) (hs : 3*t ≤ S.card) :
    ∃ T ⊆ S, S.card < T.card + t ∧ FullCross Gᶜ T (S \ T) ∧ CutConnected G T := by
  classical
  let D := S.powerset.filter fun A => A.card < t ∧ FullCross Gᶜ A (S \ A)
  have hD : ∀ A, A ∈ D ↔ A ⊆ S ∧ A.card < t ∧ FullCross Gᶜ A (S \ A) := by
    intro A
    simp only [D, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨R,hr,hmax⟩ := Finset.exists_max_image D Finset.card
    ⟨∅,(hD _).mpr ⟨Finset.empty_subset _,by simpa,by simp [FullCross]⟩⟩
  obtain ⟨hrS,hrc,hcr⟩ := (hD _).mp hr
  let T := S \ R
  have ct : T.card + R.card = S.card := Finset.card_sdiff_add_card_eq_card hrS
  have htS : T ⊆ S := Finset.sdiff_subset
  have aux : ∀ A ⊆ T, A.Nonempty → FullCross Gᶜ A (T \ A) → (T \ A).card < t := by
    intro A ha hne hcross
    by_contra! hn
    have h₁ : FullCross Gᶜ (R ∪ A) (S \ (R ∪ A)) := separated_grow hcr hcross
    have h₂ : S \ (R ∪ A) = T \ A := by ext; simp [T]; tauto
    rw [h₂] at h₁
    have h₃ : R ∪ A ⊆ S := Finset.union_subset hrS (ha.trans htS)
    have h₄ : (R ∪ A).card < t := by
      exact lt_of_not_ge fun h' => h _ h₃ _ (Finset.sdiff_subset.trans htS) h' hn h₁
    rw [← h₂] at h₁
    have hv := hmax _ ((hD _).mpr ⟨h₃,h₄,h₁⟩)
    have dis : Disjoint R A := Finset.disjoint_left.mpr
      (fun _ e e' => (Finset.mem_sdiff.mp (ha e')).2 e)
    rw [Finset.card_union_of_disjoint dis] at hv
    have hA := Finset.card_pos.mpr hne
    omega
  refine ⟨T,htS,by omega,?_,?_⟩
  · intro y hy x hx
    obtain ⟨hxS,hxT⟩ := Finset.mem_sdiff.mp hx
    have hxR : x ∈ R := by
      by_contra hn
      exact hxT (Finset.mem_sdiff.mpr ⟨hxS,hn⟩)
    exact (hcr _ hxR _ hy).symm
  · intro A ha hne hne'
    by_contra hn
    have no : FullCross Gᶜ A (T \ A) := by
      intro y hy x hx
      obtain ⟨hxT,hxA⟩ := Finset.mem_sdiff.mp hx
      rw [SimpleGraph.compl_adj]
      exact ⟨fun e => hxA (e ▸ hy),fun e => hn ⟨x,hxT,hxA,y,hy,e.symm⟩⟩
    have h₁ := aux A ha hne no
    obtain ⟨x,hx,hx'⟩ := hne'
    have h₂ := aux (T \ A) Finset.sdiff_subset ⟨x,Finset.mem_sdiff.mpr ⟨hx,hx'⟩⟩
      (by rw [Finset.sdiff_sdiff_eq_self ha]; exact fullCross_reverse no)
    rw [Finset.sdiff_sdiff_eq_self ha] at h₂
    have h₃ := Finset.card_sdiff_add_card_eq_card ha
    omega

end Ehb
