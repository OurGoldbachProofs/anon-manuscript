import GraphMatroidApexCore.Classes

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section

variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ}
local notation "K" => ZMod p
abbrev Tri (Q : Type*) := Q × Q × Q
def moved (g : Tri Q) (S : Support Q) : Support Q :=
  fun x y => S (g.1⁻¹*x*g.2.1) (g.2.1⁻¹*y*g.2.2)

@[instance_reducible] def turns (Q : Type*) [Group Q] : MulAction (Tri Q) (Support Q) where
  smul := moved
  one_smul S := by change moved 1 S = S; funext x y; simp [moved]
  mul_smul a b S := by change moved (a*b) S = moved a (moved b S); funext x y; simp [moved,mul_assoc]

attribute [local instance] turns
abbrev St (S : Support Q) := stabilizer (Tri Q) S
abbrev O (S : Support Q) := orbit (Tri Q) S
theorem stab {g : Tri Q} {S : Support Q} (h : g ∈ St S) {x y : Q} (e : S x y) :
    S (g.1*x*g.2.1⁻¹) (g.2.1*y*g.2.2⁻¹) := by
  have a : moved g S = S := h
  rw [← a]
  simpa [moved,mul_assoc] using e

theorem orbitSize [Finite Q] (S : Support Q) : Nat.card (O S) * Nat.card (St S) = Nat.card Q^3 := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer (Tri Q) S),
    ← card_eq_card_quotient_mul_card_subgroup]
  simp [Tri]; ring

theorem orbitLower [Finite Q] {S : Support Q} (h : Rigid S) : Nat.card Q ≤ Nat.card (O S) := by
  let f (x : Q) : O S := ⟨_,mem_orbit S ((1,1,x) : Tri Q)⟩
  apply Nat.card_le_card_of_injective f
  intro a b e
  have eq : moved (1,1,a) S = moved (1,1,b) S := congrArg Subtype.val e
  apply inv_mul_eq_one.mp
  apply h
  intro x y he
  have z := congrFun (congrFun eq x) (y*a⁻¹)
  simpa [moved,← mul_assoc] using z.mp (by simpa [moved] using he)

variable {C : Cover p G Q}
def shiftMap (a b : G) : G ≃ G := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
def send (g : Tri G) (f : Maps G) : Maps G :=
  carry (shiftMap g.1 g.2.1) (shiftMap g.2.1 g.2.2) f (by
    intro x y e
    apply f.property.2
    apply mul_right_cancel (b := g.2.2⁻¹)
    simpa [shiftMap,mul_assoc] using e)

theorem sent (g : Tri G) (f : Maps G) (x : G) :
    (send g f).val (g.1*x*g.2.1⁻¹) = g.2.1*f.val x*g.2.2⁻¹ := by
  simp [send,carry,shiftMap,mul_assoc]

theorem sentSupport (C : Cover p G Q) (g : Tri G) (f : Maps G) :
    traceOf C (send g f) = moved (C.π g.1,C.π g.2.1,C.π g.2.2) (traceOf C f) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨t,rfl,rfl⟩
    obtain ⟨u,hu⟩ := (shiftMap g.1 g.2.1).surjective t
    change g.1*u*g.2.1⁻¹ = t at hu
    subst t
    refine ⟨u,?_,?_⟩ <;> simp [↓sent,mul_assoc]
  · rintro ⟨u,hu,hv⟩
    refine ⟨g.1*u*g.2.1⁻¹,?_,?_⟩ <;> simp [↓sent,hu,hv,mul_assoc]

theorem sameCount [Finite G] (C : Cover p G Q) {S T : Support Q} (e : T ∈ O S) :
    Nat.card (Layer C T) = Nat.card (Layer C S) := by
  obtain ⟨⟨a,b,c⟩,rfl⟩ := e
  obtain ⟨u,rfl⟩ := C.onto a
  obtain ⟨v,rfl⟩ := C.onto b
  obtain ⟨w,rfl⟩ := C.onto c
  let g := (u,v,w)
  have hi : Injective (send g) := by
    intro f f' eq
    apply Subtype.ext
    funext x
    have h := congrFun (congrArg Subtype.val eq) (g.1*x*g.2.1⁻¹)
    simpa [sent] using h
  symm
  apply Nat.card_congr
  apply (Equiv.ofBijective _ ⟨hi,Finite.surjective_of_injective hi⟩).subtypeEquiv
  intro f
  change _ ↔ traceOf C (send g f) = _
  rw [sentSupport]
  exact (MulAction.injective (C.π u,C.π v,C.π w)).eq_iff.symm

abbrev Bundle (C : Cover p G Q) (S : Support Q) := {f : Maps G // O (traceOf C f) = O S}

theorem bundleSize [Finite G] [Finite Q] (C : Cover p G Q) (S : Support Q) :
    Nat.card (Bundle C S) = Nat.card (O S) * Nat.card (Layer C S) := by
  classical
  let g : Bundle C S → O S := fun f => ⟨traceOf C f.val, orbit_eq_iff.mp f.property⟩
  have h (t : O S) : Nat.card {z // g z = t} = Nat.card (Layer C S) := by
    rw [← sameCount C t.property]
    exact Nat.card_congr {
      toFun := fun z => ⟨z.val.val,congrArg Subtype.val z.property⟩
      invFun := fun z => ⟨⟨z.val,by rw [z.property];exact orbit_eq_iff.mpr t.property⟩,Subtype.ext z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ := Fintype.ofFinite (O S)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  simp [h]

theorem sameQuality [Finite Q] {S T : Support Q} (e : T ∈ O S) (few : Few S) (rig : Rigid S) :
    Few T ∧ Rigid T := by
  obtain ⟨⟨a,b,c⟩,rfl⟩ := e
  change Few (moved (a,b,c) S) ∧ Rigid (moved (a,b,c) S)
  constructor
  · apply lt_of_le_of_lt _ few
    apply Nat.card_le_card_of_injective (fun x => (⟨a⁻¹*x.val*b,?_⟩ : {x // Pure S x}))
    · intro x y h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
    · intro y z hy hz
      have he := x.property (b*y*c⁻¹) (b*z*c⁻¹) (by simpa [moved,mul_assoc] using hy)
        (by simpa [moved,mul_assoc] using hz)
      simpa using he
  · intro u hu
    have eq := rig (c⁻¹*u*c) (by
      intro x y hy
      simpa [moved,mul_assoc] using hu (a*x*b⁻¹) (b*y*c⁻¹) (by simpa [moved,mul_assoc] using hy))
    have w := congrArg (fun x => c*x*c⁻¹) eq
    simpa [mul_assoc] using w

theorem countByOrbit [Finite G] [Finite Q] (C : Cover p G Q)
    (h : ∀ S, Layer C S → p^9 ∣ Nat.card (Bundle C S)) : p^9 ∣ Total G := by
  apply partition (fun f => O (traceOf C f))
  intro f
  exact h _ ⟨f,rfl⟩

end
end GraphMatroidApex
