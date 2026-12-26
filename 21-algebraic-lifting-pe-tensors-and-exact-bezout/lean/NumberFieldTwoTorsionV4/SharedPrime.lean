import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV4.SharedPrime

def incompatible (a b c d : Nat) : Prop :=
  (a ||| b) &&& (c ||| d) ≠ 0 ∧ a &&& c = 0 ∧ b &&& d = 0

/-- A choice can be forced in a fibre only by opposite singletons. -/
theorem opposite (x y : Bool → Prop) (h : (∃ z, x z) ∧ ∃ z, y z) :
    (¬ ∃ z, x z ∧ y z) ↔ ∃ z, (∀ t, x t ↔ t = z) ∧ (∀ t, y t ↔ t = !z) := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h
  constructor
  · intro bad
    have sep (p q : Bool) (hp : x p) (hq : y q) : p = !q := by
      have ne : p ≠ q := fun eq => bad ⟨q,eq ▸ hp,hq⟩
      cases p <;> cases q <;> simp_all
    have e := sep i j hi hj
    refine ⟨i,fun t => ⟨fun ht => (sep t j ht hj).trans e.symm, ?_⟩,fun t => ⟨?_,?_⟩⟩
    · rintro rfl
      exact hi
    · intro ht
      rw [sep i t hi ht, Bool.not_not]
    · intro ht
      rw [ht,e,Bool.not_not]
      exact hj
  · rintro ⟨z,hx,hy⟩ ⟨t,ht,hu⟩
    have ne := ((hx t).mp ht).symm.trans ((hy t).mp hu)
    cases z <;> contradiction

theorem allowed (b k : Nat) :
    b + k ≤ 1 ↔ (b = 0 ∧ k ≤ 1) ∨ (b = 1 ∧ k = 0) := by omega

/-- The private choices on the two sides are independent. -/
theorem shared_failure {I : Type} (x y : I → Bool → Prop) :
    (¬∃ i z, x i z ∧ y i z) ↔
    ∀ i, (∃ z, x i z) → (∃ z, y i z) →
      ∃ z, (∀ t, x i t ↔ t = z) ∧ (∀ t, y i t ↔ t = !z) := by
  constructor
  · intro h i hx hy
    exact (opposite _ _ ⟨hx,hy⟩).mp (fun ⟨z,a,b⟩ => h ⟨i,z,a,b⟩)
  · rintro h ⟨i,z,a,b⟩
    exact (opposite (x i) (y i) ⟨⟨z,a⟩,z,b⟩).mpr (h i ⟨z,a⟩ ⟨z,b⟩) ⟨z,a,b⟩

theorem radicand_2 : incompatible 0xee0000 0xaaaafa00 0xaf00aaaa 0xbb := by
  unfold incompatible
  decide +kernel

theorem radicand_3 : incompatible 0xdeedcc 0xdd 0xee000000 0xccedde00 := by
  unfold incompatible
  decide +kernel

theorem radicand_5 : incompatible 0xffffff 0xff 0xfa000000 0xaabbbe00 := by
  unfold incompatible
  decide +kernel

theorem radicand_6 : incompatible 0x7d003cbe 0x3f00 0xfc0000 0x7d3c00be := by
  unfold incompatible
  decide +kernel

theorem radicand_neg1 : incompatible 0xff 0x95 0x0 0x6a := by
  unfold incompatible
  decide +kernel

theorem radicand_neg2 : incompatible 0xdf 0x0 0x0 0xff := by
  unfold incompatible
  decide +kernel

theorem radicand_neg3 : incompatible 0x0 0xf0 0xfa 0xf := by
  unfold incompatible
  decide +kernel

theorem radicand_neg7 : incompatible 0x8888 0xb0bb 0x7272 0x4044 := by
  unfold incompatible
  decide +kernel

theorem radicand_neg11 : incompatible 0xfb 0x0 0x0 0xff := by
  unfold incompatible
  decide +kernel

theorem radicand_neg19 : incompatible 0xfa 0xf 0x0 0xf0 := by
  unfold incompatible
  decide +kernel

theorem radicand_neg43 : incompatible 0xfa 0x0 0x0 0xfa := by
  unfold incompatible
  decide +kernel

theorem radicand_neg67 : incompatible 0x5 0x5f 0xfa 0xa0 := by
  unfold incompatible
  decide +kernel

theorem radicand_neg163 : incompatible 0x5 0x5f 0xfa 0xa0 := by
  unfold incompatible
  decide +kernel

end NumberFieldTwoTorsionV4.SharedPrime
