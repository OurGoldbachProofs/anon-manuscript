import Mathlib

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section

variable {X I : Type*}

theorem partition [Finite X] {Y : Type*} [Finite Y] (f : X → Y) {d : ℕ}
    (h : ∀ x, d ∣ Nat.card {z // f z = f x}) : d ∣ Nat.card X := by
  classical
  let _ := Fintype.ofFinite Y
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  refine Finset.dvd_sum fun y _ => ?_
  by_cases a : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := a
    exact h x
  let _ : IsEmpty {z // f z = y} := ⟨fun z => a ⟨_,z.property⟩⟩
  simp

theorem packets [Finite X] [Finite I] (act : I → X → X)
    (unit : ∀ x, ∃ i, act i x = x)
    (comp : ∀ i j x, ∃ k, act i (act j x) = act k x)
    (inj : ∀ x, Injective fun i => act i x) : Nat.card I ∣ Nat.card X := by
  let B (x : X) := Set.range fun i => act i x
  have size (x : X) : Nat.card I = Nat.card (B x) := Nat.card_congr (Equiv.ofInjective _ (inj x))
  apply partition B
  intro x
  have h : {z | B z = B x} = B x := by
    ext z
    change B z = B x ↔ z ∈ B x
    constructor
    · intro e
      rw [← e]
      exact unit z
    rintro ⟨j,rfl⟩
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨i,rfl⟩
      obtain ⟨k,hk⟩ := comp i j x
      exact ⟨k,hk.symm⟩
    · simp only [← Nat.card_coe_set_eq,← size,le_refl]
    · exact Set.toFinite _
  change Nat.card I ∣ Nat.card {z | B z = B x}
  rw [h,← size]

variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ}
local notation "K" => ZMod p

abbrev Maps (G : Type*) [Group G] :=
  {f : G → G // Injective f ∧ Injective fun x => x * f x}
def Total (G : Type*) [Group G] := Nat.card (Maps G)

def carry (r c : G ≃ G) (f : Maps G)
    (h : ∀ x y, r x * c (f.val x) = r y * c (f.val y) → x = y) : Maps G :=
  ⟨fun x => c (f.val (r.symm x)), c.injective.comp (f.property.1.comp r.symm.injective), by
    intro x y e
    exact r.symm.injective (h _ _ (by simpa using e))⟩

theorem carried (r c : G ≃ G) (f : Maps G) (h) (x : G) :
    (carry r c f h).val (r x) = c (f.val x) := by simp [carry]

structure Cover (p : ℕ) (G Q : Type*) [Group G] [Group Q] where
  π : G →* Q
  onto : Surjective π
  z : ZMod p → G
  add : ∀ i j, z (i+j) = z i * z j
  zero : z 0 = 1
  inj : Injective z
  central : ∀ i x, Commute (z i) x
  kill : ∀ i, π (z i) = 1
  lift : ∀ {x y}, π x = π y → ∃ i, z i * x = y

structure Characters (p : ℕ) (Q A : Type*) [Group Q] [AddCommGroup A] where
  ev : A → Q → ZMod p
  sum : ∀ a b x, ev (a+b) x = ev a x + ev b x
  prod : ∀ a x y, ev a (x*y) = ev a x + ev a y
  sep : ∀ a, (∀ x, ev a x = 0) → a = 0

variable [AddCommGroup A] (D : Characters p Q A)

@[simp] theorem Characters.ezero (x : Q) : D.ev 0 x = 0 := by
  simpa using (D.sum 0 0 x).symm
@[simp] theorem Characters.eone (a : A) : D.ev a 1 = 0 := by
  simpa using (D.prod a 1 1).symm

abbrev Support (Q : Type*) := Q → Q → Prop
variable (C : Cover p G Q)
def traceOf (f : Maps G) : Support Q :=
  fun x y => ∃ t, C.π t = x ∧ C.π (f.val t) = y

abbrev Layer (S : Support Q) := {f : Maps G // traceOf C f = S}
def Pure (S : Support Q) (x : Q) := ∀ y y', S x y → S x y' → y = y'
def Rigid (S : Support Q) := ∀ a : Q, (∀ x y, S x y → S x (y*a)) → a = 1
def Few (S : Support Q) := Nat.card {x // Pure S x} < 9

variable {C} {S : Support Q}

theorem edge (f : Layer C S) (x : G) : S (C.π x) (C.π (f.val.val x)) := by
  exact (congrFun (congrFun f.property _) _).mp ⟨x,rfl,rfl⟩

theorem hasRow (f : Layer C S) (x : Q) : ∃ y, S x y := by
  obtain ⟨t,rfl⟩ := C.onto x
  exact ⟨_,edge f t⟩

theorem hasCol [Finite G] (f : Layer C S) (y : Q) : ∃ x, S x y := by
  obtain ⟨t,rfl⟩ := C.onto y
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective f.val.property.1 t
  exact ⟨_,edge f x⟩

variable [Fact p.Prime]
theorem spread {B : Type*} (a : K) (ha : a ≠ 0) (F : K → B) (h : ∀ i, F (a+i) = F i) (i : K) :
    F i = F 0 := by
  have e (n : ℕ) : F (n*a) = F 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,add_comm,h,ih]
  simpa [div_mul_cancel₀ _ ha] using e (i/a).val

theorem thin (f : Layer C S) (x : Q) : Nat.card {y // S x y} ≤ p := by
  obtain ⟨t,rfl⟩ := C.onto x
  let g : K → {y // S (C.π t) y} := fun i =>
    ⟨_,by simpa [C.kill] using edge f (C.z i * t)⟩
  have h : Surjective g := by
    rintro ⟨y,hy⟩
    rw [← f.property] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    obtain ⟨i,rfl⟩ := C.lift hu.symm
    exact ⟨i,rfl⟩
  simpa using Nat.card_le_card_of_surjective g h

end
end GraphMatroidApex
