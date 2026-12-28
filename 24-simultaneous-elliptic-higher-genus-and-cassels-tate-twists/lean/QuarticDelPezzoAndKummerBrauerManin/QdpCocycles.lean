module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G)

abbrev Chain (G : Type) := G → Slot → ℤ

/-- The coordinates are attached to the outgoing index, so z(g,i) lives at p(g)i. -/
structure Cocycle (z : Chain G) : Prop where
  comp : ∀ g h i, z (g*h) i = z g (A.p h i) + A.s g (A.p h i) * z h i
  root : ∀ g, (∑ i, z g i) % 2 = 0

def cycles : AddSubgroup (Chain G) where
  carrier := {z | Cocycle A z}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    intro a b ha hb
    change Cocycle A a at ha
    change Cocycle A b at hb
    constructor
    · intro g h i
      simp only [Pi.add_apply, ha.comp, hb.comp]
      ring
    · intro g
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      have := ha.root g
      have := hb.root g
      omega
  neg_mem' := by
    intro a ha
    change Cocycle A a at ha
    constructor
    · intro g h i
      simp only [Pi.neg_apply, ha.comp]
      ring
    · intro g
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      have := ha.root g
      omega

def Integrates (z : Chain G) (v : Slot → ℤ) : Prop :=
  ∀ g i, v (A.p g i) = A.s g i * v i + 2 * z g i

def ConstantParity (v : Slot → ℤ) : Prop := ∀ i j, v i % 2 = v j % 2

theorem integrates_add {x y : Chain G} {u v : Slot → ℤ}
    (h : Integrates A x u) (k : Integrates A y v) : Integrates A (x+y) (u+v) := by
  intro g i
  simp only [Pi.add_apply, h g i, k g i]
  ring

theorem integrates_sub {x y : Chain G} {u v : Slot → ℤ}
    (h : Integrates A x u) (k : Integrates A y v) : Integrates A (x-y) (u-v) := by
  intro g i
  simp only [Pi.sub_apply, h g i, k g i]
  ring

def boundaries : AddSubgroup (cycles A) where
  carrier := {z | ∃ v, ConstantParity v ∧ Integrates A z.val v}
  zero_mem' := by exact ⟨0, fun _ _ => rfl, by intro g i; simp⟩
  add_mem' := by
    rintro x y ⟨u,hu,h⟩ ⟨v,hv,k⟩
    exact ⟨u+v, fun i j => by
      simp only [Pi.add_apply]
      have := hu i j
      have := hv i j
      omega, integrates_add A h k⟩
  neg_mem' := by
    rintro x ⟨u,hu,h⟩
    refine ⟨-u, fun i j => ?_, ?_⟩
    · simp only [Pi.neg_apply]
      have := hu i j
      omega
    · intro g i
      change -u (A.p g i) = A.s g i * -u i + 2 * -x.val g i
      rw [h g i]
      ring

abbrev HOne := (cycles A) ⧸ boundaries A
def classOf : cycles A →+ HOne A := QuotientAddGroup.mk' (boundaries A)

theorem class_zero (z : cycles A) : classOf A z = 0 ↔
    ∃ v, ConstantParity v ∧ Integrates A z.val v := by
  change z ∈ (QuotientAddGroup.mk' (boundaries A)).ker ↔ _
  rw [QuotientAddGroup.ker_mk']
  rfl

end Qdp
