import VizingCartesianDominationSystems.VcdSun

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} {G : SimpleGraph V} {S : Finset V}

def Sealed (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y, Near G x y → y ∈ S

def piece (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  G.induce (S : Set V)

theorem piece_near {x y : S} :
    Near (piece G S) x y ↔ Near G x.val y.val :=
  or_congr Subtype.ext_iff Iff.rfl

theorem piece_upper (G : SimpleGraph V) (S : Finset V) :
    cost G S ≤ gamma (piece G S) := by
  classical
  obtain ⟨D,he,hd⟩ := minimumSet (piece G S)
  rw [← he]
  refine (cost_le G (D := D.image Subtype.val) ?_).trans Finset.card_image_le
  intro x hx
  obtain ⟨y,hy,hn⟩ := hd ⟨x,hx⟩
  exact ⟨y.val,Finset.mem_image_of_mem _ hy,piece_near.mp hn⟩

theorem piece_lower (hs : Sealed G S) (D : Finset V) (hd : Covers G S D) :
    gamma (piece G S) ≤ (select D (· ∈ S)).card := by
  let T := select (Finset.univ : Finset S) (fun x => x.val ∈ D)
  have h : Dominates (piece G S) T := by
    intro x
    obtain ⟨y,hy,hn⟩ := hd x x.property
    exact ⟨⟨y,hs _ x.property y hn⟩,selected.mpr ⟨Finset.mem_univ _,hy⟩,piece_near.mpr hn⟩
  refine (gamma_le _ h).trans (Finset.card_le_card_of_injOn Subtype.val ?_ ?_)
  · exact fun x hx => selected.mpr ⟨(selected.mp hx).2,x.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he

theorem piece_cost (hs : Sealed G S) : gamma (piece G S) = cost G S := by
  obtain ⟨D,he,hd⟩ := optimal G S
  exact le_antisymm ((piece_lower hs D hd).trans
    ((Finset.card_le_card (sub_select _ _)).trans he.le)) (piece_upper G S)

theorem piece_box [Fintype W] {H : SimpleGraph W} {D : Finset (V × W)}
    (hd : Dominates (G.boxProd H) D) (hs : Sealed G S) :
    gamma ((piece G S).boxProd H) ≤ (select D (fun z => z.1 ∈ S)).card := by
  let f : S × W → V × W := fun z => (z.1.val,z.2)
  let T := select Finset.univ fun z => f z ∈ D
  have h : Dominates ((piece G S).boxProd H) T := by
    rintro ⟨x,w⟩
    obtain ⟨⟨y,v⟩,hy,hn⟩ := hd (x.val,w)
    rcases (product_near G H).mp hn with ⟨a,rfl⟩|⟨a,e⟩
    · exact ⟨(⟨y,hs _ x.property y a⟩,_),selected.mpr ⟨Finset.mem_univ _,hy⟩,
        (product_near _ _).mpr (Or.inl ⟨piece_near.mpr a,rfl⟩)⟩
    · subst y
      exact ⟨(x,v),selected.mpr ⟨Finset.mem_univ _,hy⟩,
        (product_near _ _).mpr (Or.inr ⟨a,rfl⟩)⟩
  refine (gamma_le _ h).trans (Finset.card_le_card_of_injOn f ?_ ?_)
  · exact fun z hz => selected.mpr ⟨(selected.mp hz).2,z.1.property⟩
  · exact fun _ _ _ _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : V × W => z.2) he)

end VizingCartesianDominationSystems
