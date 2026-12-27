import ListEdgeColoringPfaffianAndBurnsideSystems.LecLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers

variable {d p : ℕ}

abbrev Vertex (d : ℕ) := Option (Fin d)

/-- The dummy symbol is moved to none, both on the two vertex axes and on
the colour axis. -/
abbrev Square (d : ℕ) :=
  {r : Vertex d → Equiv.Perm (Vertex d) // (∀ i, r i i = none) ∧ ∀ i j, r i j = r j i}

def toSquare (e : V p ≃ Vertex d) (he : e (.inr 0) = none) (c : Board p) : Square d :=
  ⟨fun i => e.permCongr (row c (e.symm i)), by
    constructor
    · intro i
      change e (row c (e.symm i) (e.symm i)) = none
      rw [diag, he]
    intro i j
    exact congrArg e (flip c _ _)⟩

def unlabel (e : V p ≃ Vertex d) (he : e (.inr 0) = none) (r : Square d) : Board p :=
  ⟨fun i => e.symm.permCongr (r.val (e i)), by
    constructor
    · intro i
      change e.symm (r.val (e i) (e i)) = Sum.inr 0
      rw [r.property.1, ← he, Equiv.symm_apply_apply]
    intro i j
    exact congrArg e.symm (r.property.2 _ _)⟩

def boardEquiv (e : V p ≃ Vertex d) (he : e (.inr 0) = none) : Board p ≃ Square d where
  toFun := toSquare e he
  invFun := unlabel e he
  left_inv c := by
    apply ext
    intro i j
    change e.symm (e (row c (e.symm (e i)) (e.symm (e j)))) = row c i j
    simp
  right_inv r := by
    apply Subtype.ext
    funext i
    apply Equiv.ext
    intro j
    change e (e.symm (r.val (e (e.symm i)) (e (e.symm j)))) = r.val i j
    simp

def squareWeight (r : Square d) : ℤ :=
  ∏ i, (Equiv.Perm.sign (r.val i) : ℤ)

variable [NeZero p]

theorem toSquare_weight (e : V p ≃ Vertex d) (he : e (.inr 0) = none) (c : Board p) :
    squareWeight (toSquare e he c) = weight c := by
  unfold squareWeight weight
  apply Fintype.prod_equiv e.symm
  intro i
  exact congrArg (fun u : ℤˣ => (u : ℤ)) (Equiv.Perm.sign_permCongr e (row c (e.symm i)))

theorem pointed_vertices (p : ℕ) [NeZero p] :
    ∃ e : V p ≃ Vertex (2 * p - 1), e (.inr 0) = none := by
  have cp : Fintype.card (V p) = Fintype.card (Vertex (2 * p - 1)) := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_option, Fintype.card_fin]
    have := NeZero.ne p
    omega
  let e := Fintype.equivOfCardEq cp
  exact ⟨e.trans (Equiv.swap (e (.inr 0)) none), Equiv.swap_apply_left _ _⟩

end Lec.Layers
