import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdNormalForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {H : Type*} [Group H] (a b : H)

theorem wordOnA : wordValue a b pa = a := by simp [wordValue, coreValue, repValue, pa]
theorem wordOnB : wordValue a b pb = b := by simp [wordValue, coreValue, repValue, pb]
theorem wordOnOne : wordValue a b 1 = 1 := by
  change wordValue a b ⟨(0,0,0),.e⟩ = 1
  simp [wordValue, coreValue, repValue]

theorem wordMul (u : b*a^2=(a^2)⁻¹*b) (v : a*b^2=(b^2)⁻¹*a) (h : P) :
    ∀ g : P, wordValue a b (g*h) = wordValue a b g * wordValue a b h := by
  induction generatedP h using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    intro g
    rcases hx with rfl|rfl
    · rw [wordOnA, show pa = repP .a from rfl, wordStep a b u v, stepA a b u v,
        ← mul_assoc]; rfl
    · rw [wordOnB, show pb = repP .b from rfl, wordStep a b u v, stepB a b v,
        ← mul_assoc]; rfl
  | one => simp [wordOnOne]
  | mul x y _ _ ih jh =>
    intro g
    rw [← mul_assoc, jh, ih, jh, mul_assoc]
  | inv x _ ih =>
    intro g
    have i := ih x⁻¹
    rw [inv_mul_cancel, wordOnOne] at i
    apply mul_right_cancel (b := wordValue a b x)
    rw [← ih, inv_mul_cancel_right, mul_assoc, ← i, mul_one]

theorem presentationP (u : b⁻¹*a^2*b=(a^2)⁻¹) (v : a⁻¹*b^2*a=(b^2)⁻¹) :
    ∃! f : P →* H, f pa = a ∧ f pb = b := by
  have swap (t x : H) (h : t⁻¹*x*t=x⁻¹) : t*x=x⁻¹*t := by
    have hx : SemiconjBy t x⁻¹ x := by
      unfold SemiconjBy; rw [← h, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    simpa only [inv_inv] using hx.inv_right.eq
  let f : P →* H :=
    { toFun := wordValue a b
      map_one' := wordOnOne a b
      map_mul' := fun g h => wordMul a b (swap _ _ u) (swap _ _ v) h g }
  have p : f pa = a := wordOnA a b
  have q : f pb = b := wordOnB a b
  exact ⟨f, ⟨p,q⟩, fun k hk => pExt k f (hk.1.trans p.symm) (hk.2.trans q.symm)⟩

end KaplanskyCharZeroAndTorsionFreeGroupRings
