import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace GraphMatroidFrontier
open Function
variable {X Y A : Type*}

theorem cardFibers [Finite X] [Finite Y] (f : X → Y) (n : ℕ)
    (h : ∀ y, Nat.card {x // f x = y} = n) : Nat.card X = Nat.card Y * n := by
  let _ := Fintype.ofFinite Y
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp [h]

theorem dvdFibers [Finite X] [Finite Y] (f : X → Y) (n : ℕ)
    (h : ∀ y, n ∣ Nat.card {x // f x = y}) : n ∣ Nat.card X := by
  let _ := Fintype.ofFinite Y
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  exact Finset.dvd_sum fun y _ => h y

theorem sameSize {s t : X → Prop} (e : X ≃ X) (h : ∀ x, s x ↔ t (e x)) :
    Nat.card (Subtype s) = Nat.card (Subtype t) := by
  exact Nat.card_congr (e.subtypeEquiv h)

structure Moves (A X : Type*) where
  act : A → X → X
  unit : ∀ x, ∃ a, act a x = x
  rebase : ∀ a, ∃ e : A ≃ A, ∀ b x, act (e b) x = act b (act a x)

namespace Moves
variable (m : Moves A X)
def block (x : X) := Set.range (fun a => m.act a x)

theorem eqBlock (a : A) (x : X) : m.block (m.act a x) = m.block x := by
  obtain ⟨e,h⟩ := m.rebase a
  ext z
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨e b,h b x⟩
  · rintro ⟨b,rfl⟩
    exact ⟨e.symm b, by dsimp only; rw [← h, e.apply_symm_apply]⟩

theorem inBlock (x : X) : x ∈ m.block x := m.unit x

variable [Finite X]

theorem blockDvd [Finite A] (post : ∀ a, ∃ e : A ≃ A, ∀ b x, m.act (e b) x = m.act a (m.act b x))
    (inv : ∀ a, Injective (m.act a)) (x : X) : Nat.card (m.block x) ∣ Nat.card A := by
  let g : A → m.block x := fun a => ⟨m.act a x,a,rfl⟩
  refine ⟨Nat.card {a // m.act a x = x}, cardFibers g _ ?_⟩
  rintro ⟨_,a,rfl⟩
  obtain ⟨e,h⟩ := post a
  symm
  apply sameSize e
  intro b
  rw [Subtype.ext_iff]
  change _ ↔ m.act (e b) x = _
  rw [h,(inv a).eq_iff]

theorem byBlocks {Z : Type*} [Finite Z] (f : Z → X) (n : ℕ)
    (constant : ∀ a x, Nat.card {z // f z = m.act a x} = Nat.card {z // f z = x})
    (bound : ∀ x, n ∣ Nat.card (m.block x) * Nat.card {z // f z = x}) :
    n ∣ Nat.card Z := by
  classical
  refine dvdFibers (m.block ∘ f) n fun b => ?_
  by_cases hb : ∃ x, m.block x = b
  · obtain ⟨x,rfl⟩ := hb
    let g : {z // m.block (f z) = m.block x} → m.block x :=
      fun z => ⟨f z.val, (congrArg (fun s => f z.val ∈ s) z.property).mp (m.inBlock (f z.val))⟩
    change n ∣ Nat.card {z // m.block (f z) = m.block x}
    have H : ∀ y, Nat.card {z // g z = y} = Nat.card {z // f z = x} := by
      rintro ⟨_,a,rfl⟩
      rw [← constant a x]
      let e : {z // g z = (⟨m.act a x,a,rfl⟩ : m.block x)} ≃ {z // f z = m.act a x} :=
        { toFun := fun z => ⟨z.val.val, congrArg Subtype.val z.property⟩
          invFun := fun z => ⟨⟨z.val,by rw [z.property,m.eqBlock]⟩,Subtype.ext z.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    rw [cardFibers g _ H]
    exact bound x
  · have : IsEmpty {z // (m.block ∘ f) z = b} :=
      ⟨fun z => hb ⟨f z.val,z.property⟩⟩
    exact (show n ∣ Nat.card {z // (m.block ∘ f) z = b} by simp only [Nat.card_of_isEmpty, dvd_zero])

theorem free [Finite A] (inj : ∀ x, Injective fun a => m.act a x) : Nat.card A ∣ Nat.card X := by
  apply m.byBlocks id
  · simp
  intro x
  have h : Nat.card A = Nat.card (m.block x) :=
    Nat.card_congr (Equiv.ofInjective _ (inj x))
  exact dvd_mul_of_dvd_left (dvd_of_eq h) _

end Moves

end GraphMatroidFrontier
