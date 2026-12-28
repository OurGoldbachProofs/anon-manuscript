import ErdosHajnalBlockadesAndSixVertexSystems.EhbBGiant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- The current endpoint may lie in the connected set or already have
a neighbor in it. -/
def Touches (G : SimpleGraph V) (x : V) (S : Finset V) : Prop :=
  ∃ y ∈ S, x = y ∨ G.Adj x y

noncomputable def farSide (G : SimpleGraph V) (x : V) (S : Finset V) : Finset V := by
  classical
  exact S \ insert x (rowIn G x S)

theorem farSide_spec {G : SimpleGraph V} {x y : V} {S : Finset V} :
    y ∈ farSide G x S ↔ y ∈ S ∧ Gᶜ.Adj x y := by
  classical
  simp only [farSide,Finset.mem_sdiff,Finset.mem_insert,rowIn_spec,SimpleGraph.compl_adj]
  constructor
  · rintro ⟨hy,hn⟩
    exact ⟨hy,fun e => hn (Or.inl e.symm),fun e => hn (Or.inr ⟨hy,e⟩)⟩
  · rintro ⟨hy,he,hn⟩
    exact ⟨hy,fun h => h.elim (fun e => he e.symm) (fun e => hn e.2)⟩

theorem farSide_card (G : SimpleGraph V) (x : V) (S : Finset V) :
    S.card ≤ (farSide G x S).card + (rowIn G x S).card + 1 := by
  classical
  unfold farSide
  have h := Finset.card_le_card_sdiff_add_card (s := S) (t := insert x (rowIn G x S))
  have h' := Finset.card_insert_le x (rowIn G x S)
  omega

/-- One induced-path extension with at most d + t vertices lost. The new
connected set is anticomplete to the old endpoint. -/
theorem gyarfas_step {G : SimpleGraph V} {A : Finset V} {x : V} {t d : ℕ}
    (coh : Cohesive G A t) (ht : 0 < t) (con : CutConnected G A)
    (hx : Touches G x A) (hd : (rowIn G x A).card < d)
    (ha : 3*t+d ≤ A.card) :
    ∃ T ⊆ A, A.card < T.card + d + t ∧ CutConnected G T ∧
        (∀ z ∈ T, Gᶜ.Adj x z) ∧ ∃ y ∈ A, G.Adj x y ∧ Touches G y T := by
  classical
  let B := farSide G x A
  have hb : B ⊆ A := fun _ hz => (farSide_spec.mp hz).1
  have cb : A.card ≤ B.card + d := by
    have h := farSide_card G x A
    change A.card ≤ (farSide G x A).card + d
    omega
  obtain ⟨T,hT,ct,sep,c⟩ := cohesive_giant (cohesive_mono coh hb) ht (by omega)
  have ht' : T ⊆ A := hT.trans hb
  have far : ∀ z ∈ T, Gᶜ.Adj x z := fun _ hz => (farSide_spec.mp (hT hz)).2
  obtain ⟨w,hw,hw'⟩ := hx
  have hn : w ∉ T := by
    intro h
    exact hw'.elim (far _ h).ne ((SimpleGraph.compl_adj _ _ _).mp (far _ h)).2
  obtain ⟨y,hy,hy',z,hz,e⟩ := con T ht' (Finset.card_pos.mp (by omega)) ⟨w,hw,hn⟩
  refine ⟨T,ht',by omega,c,far,y,hy,?_,z,hz,Or.inr e⟩
  have ne : x ≠ y := by
    rintro rfl
    exact ((SimpleGraph.compl_adj _ _ _).mp (far _ hz)).2 e
  by_contra h
  have hB : y ∈ B := farSide_spec.mpr ⟨hy,(SimpleGraph.compl_adj _ _ _).mpr ⟨ne,h⟩⟩
  have n := sep z hz y (Finset.mem_sdiff.mpr ⟨hB,hy'⟩)
  exact ((SimpleGraph.compl_adj _ _ _).mp n).2 e.symm

end Ehb
