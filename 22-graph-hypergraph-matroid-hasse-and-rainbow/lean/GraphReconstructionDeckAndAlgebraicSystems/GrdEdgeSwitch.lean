import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

-- Balanced changes on a four-point set are supported on an alternating square.
theorem edgeFour_switch {a b c d e f A B C D E F : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hA : A ≤ 1) (hB : B ≤ 1) (hC : C ≤ 1) (hD : D ≤ 1) (hE : E ≤ 1) (hF : F ≤ 1)
    (s₁ : a + b + c = A + B + C) (s₂ : a + d + e = A + D + E)
    (s₃ : b + d + f = B + D + F) (s₄ : c + e + f = C + E + F) :
    (a = A ∧ b = B ∧ c = C ∧ d = D ∧ e = E ∧ f = F) ∨
    (a = A ∧ b = D ∧ c = E ∧ d = B ∧ e = C ∧ f = F) ∨
    (a = D ∧ b = B ∧ c = F ∧ d = A ∧ e = E ∧ f = C) ∨
    (a = E ∧ b = F ∧ c = C ∧ d = D ∧ e = A ∧ f = B) := by
  have s₅ : a + F = A + f := by omega
  have s₆ : b + E = B + e := by omega
  have s₇ : c + D = C + d := by omega
  by_cases h₁ : a = A
  · by_cases h₂ : b = B
    · left
      omega
    · right; left
      rcases lt_or_gt_of_ne h₂ with _ | _ <;> omega
  · right; right
    by_cases h₂ : b = B
    · left
      rcases lt_or_gt_of_ne h₁ with _ | _ <;> omega
    · right
      rcases lt_or_gt_of_ne h₁ with _ | _ <;> omega

variable {V : Type} {G H : SimpleGraph V}

theorem edgeFour_lift {a b c d : V} (casesV : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d)
    (p : Equiv.Perm V) (h₁ : EdgeAgreement G H p a b) (h₂ : EdgeAgreement G H p a c)
    (h₃ : EdgeAgreement G H p a d) (h₄ : EdgeAgreement G H p b c)
    (h₅ : EdgeAgreement G H p b d) (h₆ : EdgeAgreement G H p c d) :
    Nonempty (G ≃g H) := by
  apply edgeAgreement_iso p
  intro x y
  rcases casesV x with rfl|rfl|rfl|rfl <;> rcases casesV y with rfl|rfl|rfl|rfl <;>
    first | exact edgeAgreement_loop _ _ | assumption | apply edgeAgreement_flip; assumption

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {a b c d : V}

theorem edgeFour_realign (casesV : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (p : Equiv.Perm V)
    (s₁ : link G a b + link G a c + link G a d =
      link H (p a) (p b) + link H (p a) (p c) + link H (p a) (p d))
    (s₂ : link G a b + link G b c + link G b d =
      link H (p a) (p b) + link H (p b) (p c) + link H (p b) (p d))
    (s₃ : link G a c + link G b c + link G c d =
      link H (p a) (p c) + link H (p b) (p c) + link H (p c) (p d))
    (s₄ : link G a d + link G b d + link G c d =
      link H (p a) (p d) + link H (p b) (p d) + link H (p c) (p d)) :
    Nonempty (G ≃g H) := by
  have e := edgeFour_switch (link_le_one G a b) (link_le_one G a c) (link_le_one G a d)
    (link_le_one G b c) (link_le_one G b d) (link_le_one G c d)
    (link_le_one H (p a) (p b)) (link_le_one H (p a) (p c)) (link_le_one H (p a) (p d))
    (link_le_one H (p b) (p c)) (link_le_one H (p b) (p d)) (link_le_one H (p c) (p d))
    s₁ s₂ s₃ s₄
  rcases e with ⟨i,j,k,l,m,n⟩ | ⟨i,j,k,l,m,n⟩ | ⟨i,j,k,l,m,n⟩ | ⟨i,j,k,l,m,n⟩
  · exact edgeFour_lift casesV p i j k l m n
  · apply edgeFour_lift casesV ((Equiv.swap a b).trans p)
    all_goals
      simp only [EdgeAgreement, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      first | assumption | rwa [link_flip H]
  · apply edgeFour_lift casesV ((Equiv.swap a c).trans p)
    all_goals
      simp only [EdgeAgreement, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm]
      first | assumption | rwa [link_flip H]
  · apply edgeFour_lift casesV ((Equiv.swap a d).trans p)
    all_goals
      simp only [EdgeAgreement, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab.symm hbd, Equiv.swap_apply_of_ne_of_ne hac.symm hcd]
      first | assumption | rwa [link_flip H]

end GraphReconstructionDeckAndAlgebraicSystems
