import VizingCartesianDominationSystems.VcdOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W]

theorem rook_upper (V W : Type*) [Fintype V] [Fintype W] :
    gamma ((⊤ : SimpleGraph V).boxProd (⊤ : SimpleGraph W)) ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty W with
  | inl h =>
    have he := cost_card ((⊤ : SimpleGraph V).boxProd (⊤ : SimpleGraph W)) Finset.univ
    rw [Finset.card_univ,Fintype.card_eq_zero] at he
    exact he.trans (Nat.zero_le _)
  | inr h =>
    obtain ⟨y⟩ := h
    let f : V → V × W := fun x => (x,y)
    apply le_trans _ (Finset.card_image_le (f := f) (s := Finset.univ) |>.trans
      (Finset.card_univ : (Finset.univ : Finset V).card = _).le)
    apply gamma_le
    rintro ⟨x,z⟩
    refine ⟨f x,Finset.mem_image_of_mem _ (Finset.mem_univ _), (product_near _ _).mpr ?_⟩
    exact Or.inr ⟨(eq_or_ne z y).imp_right (fun hn => hn),rfl⟩

theorem rook_exact (V W : Type*) [Fintype V] [Fintype W] :
    gamma ((⊤ : SimpleGraph V).boxProd (⊤ : SimpleGraph W)) =
      min (Fintype.card V) (Fintype.card W) := by
  apply le_antisymm _ (min_order _ _)
  refine le_min (rook_upper V W) ?_
  rw [gamma_comm]
  exact rook_upper W V

theorem rook_not_tight :
    let K := (⊤ : SimpleGraph (Fin 2))
    gamma K * gamma K < gamma (K.boxProd K) := by
  dsimp only
  rw [rook_exact]
  have h : gamma (⊤ : SimpleGraph (Fin 2)) ≤ ({0} : Finset (Fin 2)).card := by
    apply gamma_le
    intro x
    exact ⟨0,by simp,(eq_or_ne x 0).imp_right (fun hn => hn)⟩
  rw [Finset.card_singleton] at h
  simp only [Fintype.card_fin,min_self]
  nlinarith

end VizingCartesianDominationSystems
