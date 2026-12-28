import MalleConjectureAndStackyTamagawaSystems.MstClassVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

def tamePairs (q : ℕ) (c : ConjClasses G) :=
  (y : c.carrier) × transport y.val (y.val ^ q)

theorem pairCount [Fintype G] (q : ℕ) (c : ConjClasses G) [Fintype c.carrier] :
    Nat.card (tamePairs q c) =
      ∑ y : c.carrier, Nat.card (transport y.val (y.val ^ q)) := by
  classical
  unfold tamePairs transport
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

theorem unstableEmpty (q : ℕ) (c : ConjClasses G) (h : ¬fixedClass q c) :
    IsEmpty (tamePairs q c) := by
  constructor
  rintro ⟨⟨x,hx⟩,f⟩
  rw [← ConjClasses.mem_carrier_iff_mk_eq.mp hx] at h
  exact h (fixedByConjugator _ x f.val f.property)

end MalleConjectureAndStackyTamagawaSystems
