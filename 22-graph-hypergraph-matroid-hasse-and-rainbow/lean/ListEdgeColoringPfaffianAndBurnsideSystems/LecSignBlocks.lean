import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignMatching

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E B : Type} {d : ℕ} {I : Flags E V d} {c : E → Fin d}

/-- Reindexing blocks of two flags never changes the sign. -/
theorem pairs_sign [DecidableEq E] [Fintype E] (σ : Equiv.Perm E) :
    Equiv.Perm.sign (Equiv.prodCongr σ (Equiv.refl Bool)) = 1 := by
  change Equiv.Perm.sign (Equiv.prodCongrLeft (fun _ : Bool => σ)) = 1
  rw [Equiv.Perm.sign_prodCongrLeft, Fintype.prod_bool, Int.units_mul_self]

variable (J : (B × Bool) ≃ V)

/-- The order on vertices is given by (index, endpoint) under J.
For every edge false is read before true. -/
def template (η : (Fin d × B) ≃ E) : (V × Fin d) ≃ (E × Bool) :=
  ((Equiv.prodComm V (Fin d)).trans (Equiv.prodCongr (Equiv.refl _) J.symm)).trans
    ((Equiv.prodAssoc (Fin d) B Bool).symm.trans (Equiv.prodCongr η (Equiv.refl _)))

theorem template_apply (η : (Fin d × B) ≃ E) (v : V) (a : Fin d) :
    template J η (v,a) = (η (a,(J.symm v).1),(J.symm v).2) := rfl

variable [Fintype V] [Fintype E] [Fintype B]

def matchPerm {s : Finset E} (h : Perfect I s) : Equiv.Perm V :=
  (J.symm.trans (Equiv.prodCongr (enumerate J h) (Equiv.refl _))).trans
    (Equiv.ofBijective _ h)

omit [Fintype V] in
theorem blocks (h : Proper I c) :
    (template J (ordering J h)).trans (positioned h) =
      Equiv.prodCongrLeft (fun a => matchPerm J (perfect_fiber h a)) := by
  ext ⟨v,a⟩
  · rw [Equiv.trans_apply, template_apply, positioned_apply]
    rfl
  · rw [Equiv.trans_apply, template_apply, positioned_apply]
    exact congrArg Fin.val (factorList_color J h a (J.symm v).1)

variable [DecidableEq V]

def pfSign {s : Finset E} (h : Perfect I s) : ℤˣ := Equiv.Perm.sign (matchPerm J h)

omit [Fintype E] in
theorem pfSign_from_order {s : Finset E} (h : Perfect I s) (ρ : B ≃ ↥s) :
    pfSign J h = Equiv.Perm.sign
      ((J.symm.trans (Equiv.prodCongr ρ (Equiv.refl Bool))).trans (Equiv.ofBijective _ h)) := by
  classical
  let σ := ρ.trans (enumerate J h).symm
  let P := J.permCongr (Equiv.prodCongr σ (Equiv.refl Bool))
  have hp : Equiv.Perm.sign P = 1 := by
    unfold P
    rw [Equiv.Perm.sign_permCongr, pairs_sign]
  rw [pfSign, ← mul_one (Equiv.Perm.sign _), ← hp, ← Equiv.Perm.sign_trans]
  congr 1
  ext v
  change endpoints I s (enumerate J h (J.symm (J (σ (J.symm v).1, (J.symm v).2))).1,
       (J.symm (J (σ (J.symm v).1, (J.symm v).2))).2) = endpoints I s (ρ (J.symm v).1,(J.symm v).2)
  rw [J.symm_apply_apply]
  simp [σ]

variable [DecidableEq E]

omit [Fintype B] in
theorem edge_order_sign (I : Flags E V d) (η θ : (Fin d × B) ≃ E) :
    Equiv.Perm.sign ((template J η).trans I) =
      Equiv.Perm.sign ((template J θ).trans I) := by
  let σ := η.symm.trans θ
  let Q := I.permCongr (Equiv.prodCongr σ (Equiv.refl Bool))
  have hp : Equiv.Perm.sign Q = 1 := by
    unfold Q
    rw [Equiv.Perm.sign_permCongr, pairs_sign]
  rw [← one_mul (Equiv.Perm.sign _), ← hp, ← Equiv.Perm.sign_trans]
  congr 1
  ext ⟨v,a⟩
  all_goals
    simp [Q, Equiv.permCongr_apply, template_apply, σ]

def fixedOrder (J : (B × Bool) ≃ V) (I : Flags E V d) : (Fin d × B) ≃ E := by
  apply Fintype.equivOfCardEq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, flag_count I,
    ← Fintype.card_congr J, Fintype.card_prod, Fintype.card_bool, mul_comm]

end Lec.Sign

