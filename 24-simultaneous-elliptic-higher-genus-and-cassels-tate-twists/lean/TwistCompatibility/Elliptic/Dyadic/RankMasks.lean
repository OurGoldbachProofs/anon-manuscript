import TwistCompatibility.Elliptic.Dyadic.Calculation
import TwistCompatibility.Elliptic.Instances.Masks

namespace TwistCompatibility.Elliptic.Dyadic

def entry (m : Masks) (r : Fin 2) := if r.val = 0 then m.1 else m.2

theorem entry_encode (p : Nat → Nat → Bool) (r : Fin 2) :
    entry (encode p) r = pack (p r.val) := by
  fin_cases r <;> rfl

theorem pack_bit (p : Nat → Bool) (l : Label) :
    (pack p).testBit l.val = true ↔ p l.val = true := by
  have hl : l.val < (List.range 8).length := by simp
  rw [pack,Descent.fold_mask (List.range 8) (fun j => p j = true) l.val hl,
    List.getElem_range]

theorem pack_bound (p : Nat → Bool) : pack p < 2^8 := by
  have aux (L : List Nat) :
      L.foldr (fun l m => (if p l then 1 else 0) + 2*m) 0 < 2^L.length := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldr_cons,List.length_cons,pow_succ]
      split <;> omega
  simpa only [List.length_range,pack] using aux (List.range 8)

theorem common_bit (x y : Nat) (hy : y < 2^8) :
    (x &&& y) ≠ 0 ↔ ∃ l : Label, x.testBit l.val = true ∧ y.testBit l.val = true := by
  constructor
  · intro hx
    by_contra nh
    apply hx
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · simp only [Nat.testBit_and,Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr fun h => nh ⟨⟨j,hj⟩,by simpa using h⟩
    have ht := Nat.testBit_lt_two_pow (hy.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)))
    simp [ht]
  · rintro ⟨l,hl,hr⟩ h
    have ht := congrArg (fun n : Nat => n.testBit l.val) h
    simp [hl,hr] at ht

def curveMasks (c : Descent.Curve) : Masks :=
  encode fun r l => (Descent.choices c).any fun z => Descent.score c l z == r

theorem curveMasks_iff {c : Descent.Curve} (hc : Descent.valid c = true)
    (l : Label) (r : Fin 2) :
    (entry (curveMasks c) r).testBit l.val = true ↔
      ∃ z ∈ Descent.choices c, Module.finrank Descent.F (Descent.solutions c l.val z) = r.val := by
  rw [curveMasks,entry_encode,pack_bit,List.any_eq_true]
  refine exists_congr fun z => and_congr_right fun hz => ?_
  rw [beq_iff_eq,Descent.score_eq hc (List.mem_range.mpr l.isLt) hz]

def pattern (x y : Masks) : Nat :=
  (List.range 4).foldr (fun k m =>
    let a := if k / 2 = 0 then x.1 else x.2
    let b := if k % 2 = 0 then y.1 else y.2
    (if (a &&& b) ≠ 0 then 1 else 0) + 2*m) 0

theorem pattern_bit (x y : Masks) (r s : Fin 2) :
    (pattern x y).testBit (2*r.val+s.val) = true ↔
      (entry x r &&& entry y s) ≠ 0 := by
  have hi : 2*r.val+s.val < (List.range 4).length := by rw [List.length_range]; omega
  rw [pattern,Descent.fold_mask (List.range 4)
    (fun k => ((if k / 2 = 0 then x.1 else x.2) &&&
      (if k % 2 = 0 then y.1 else y.2)) ≠ 0) _ hi,List.getElem_range,
    show (2*r.val+s.val)/2 = r.val by omega,show (2*r.val+s.val)%2 = s.val by omega]
  rfl

theorem full_iff (x y : Masks) :
    full x y = true ↔ ∀ r s : Fin 2, (entry x r &&& entry y s) ≠ 0 := by
  simp only [full,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ r s
    fin_cases r <;> fin_cases s
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · exact fun h => ⟨⟨⟨h 0 0,h 0 1⟩,h 1 0⟩,h 1 1⟩

/-- With independent private choices the four output bits are exact
existence tests on the two descent kernels at the same label. -/
theorem exact_pattern {a b : Descent.Curve} (ha : Descent.valid a = true)
    (hb : Descent.valid b = true) (r s : Fin 2) :
    (pattern (curveMasks a) (curveMasks b)).testBit (2*r.val+s.val) = true ↔
      ∃ l : Label,
        (∃ z ∈ Descent.choices a, Module.finrank Descent.F (Descent.solutions a l.val z) = r.val) ∧
        (∃ w ∈ Descent.choices b, Module.finrank Descent.F (Descent.solutions b l.val w) = s.val) := by
  have hbound : entry (curveMasks b) s < 2^8 := by
    rw [curveMasks,entry_encode]
    exact pack_bound _
  rw [pattern_bit,common_bit _ _ hbound]
  exact exists_congr fun l => and_congr (curveMasks_iff ha l r) (curveMasks_iff hb l s)

end TwistCompatibility.Elliptic.Dyadic
