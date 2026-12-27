import HigherAndOddCasselsTate.Four

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Primary
open AddSubgroup

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

lemma card_identity (f : X →+ Y) :
    Nat.card X = Nat.card f.range * Nat.card f.ker := by
  rw [card_eq_card_quotient_mul_card_addSubgroup f.ker]
  exact congrArg (· * _) (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv)

/-- The common part of the isogeny image and dual kernel is the
kernel of the restricted map. With adjointness it is the radical. -/
theorem image_size (f : X →+ Y) (g : Y →+ X)
    (comp : ∀ x, g (f x) = (2:ℕ) • x) :
    Nat.card f.range =
      Nat.card (twice X).range * Nat.card (g.ker ⊓ f.range : AddSubgroup Y) := by
  let l := g.comp f.range.subtype
  have r : l.range = (twice X).range := by
    ext x
    constructor
    · rintro ⟨⟨y,z,hz⟩,rfl⟩
      exact ⟨z,(comp z).symm.trans (congrArg g hz)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨_,y,rfl⟩,comp y⟩
  let e : l.ker ≃ ↥(g.ker ⊓ f.range : AddSubgroup Y) :=
    { toFun := fun z => ⟨z.val.val,z.property,z.val.property⟩
      invFun := fun z => ⟨⟨z.val,z.property.2⟩,z.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_identity l,r,Nat.card_congr e]

/-- Transfer along a dual pair of degree two. The numerical inputs are
the source order, the image order and the radical order on the neighbour. -/
theorem transfer (f : X →+ Y) (g : Y →+ X)
    (comp : ∀ x, g (f x) = (2:ℕ) • x)
    (killed : ∀ y : Y, (2:ℕ) • y = 0)
    (s t : ℕ) (total : Nat.card X = 2^(2*(2*s+t)))
    (im : Nat.card f.range = 2^(2*s+t))
    (rad : Nat.card (g.ker ⊓ f.range : AddSubgroup Y) = 2^t) :
    Nonempty (X ≃+ (Quaternary (2*s) × Binary (2*t))) := by
  have h : ∀ x : X, (4:ℕ) • x = 0 := by
    intro x
    rw [show 4 = (2:ℕ)*2 from rfl,mul_smul,← comp x,← map_nsmul,killed,map_zero]
  have e := image_size f g comp
  rw [im,rad,pow_add] at e
  have dbl := (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^t) e).symm
  refine assemble h ?_ dbl
  rw [twice_size X,dbl,show 2*(2*s+t) = 2*s+(2*s+2*t) by omega,pow_add] at total
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(2*s)) total

/-- Assemble the two successive ranks with the actual primary group.
The group need not be finite in the hypotheses. -/
theorem stacked_shape {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (A : Layers (ZMod 2) V W)
    (primary : ∀ x : X, ∃ n : ℕ, (2^n:ℕ) • x = 0)
    (c₀ : Nat.card (layer 2 0 X) = 2^A.dimOne)
    (c₁ : Nat.card (layer 2 1 X) = 2^A.dimTwo)
    (c₂ : Nat.card (layer 2 2 X) = 2^A.dimThree)
    (s t : ℕ) (dim : Module.finrank (ZMod 2) V = A.tors + 2*t + 2*s)
    (one : Module.finrank (ZMod 2) (LinearMap.range A.first) = 2*t)
    (two : Module.finrank (ZMod 2) (LinearMap.range A.second) = 2*s) :
    A.rank = 0 ∧ Nonempty (X ≃+ (Quaternary (2*s) × Binary (2*t))) := by
  obtain ⟨r,u,v,w⟩ := two_layers A s t dim one two
  exact ⟨r,four_shape primary (by rw [c₀,u,add_comm]) (by rw [c₁,v]) (by rw [c₂,w,pow_zero])⟩

end Primary

end HigherAndOddCasselsTate
