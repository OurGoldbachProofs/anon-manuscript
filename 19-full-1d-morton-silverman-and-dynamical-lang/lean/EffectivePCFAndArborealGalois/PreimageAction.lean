import Mathlib
import EffectivePCFAndArborealGalois.BinaryPortraits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.PreimageAction

export EffectivePCFAndArborealGalois.BinaryPortraits (Fork W wreath move Leaf mul_flip mul_part)

abbrev Ω := AlgebraicClosure ℚ
abbrev Γ := Ω ≃ₐ[ℚ] Ω

def quad {K : Type*} [Field K] (m k x : K) := (x-m)^2 + k

noncomputable def root (k : ℚ) (x : Ω) : Ω :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (x-k) (n := 2) (by decide))

theorem root_square (k : ℚ) (x : Ω) : root k x ^ 2 = x-k :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (x-k) (n := 2) (by decide))

noncomputable def scalar (e : ℤˣ) : Ω := (e.val : Ω)

theorem scalar_inj : Function.Injective scalar := by
  intro a b h
  exact Units.ext (Int.cast_injective (α := Ω) h)

@[simp]
theorem scalar_mul (a b : ℤˣ) : scalar (a*b) = scalar a * scalar b := by
  simp [scalar]

@[simp]
theorem fixed_scalar (g : Γ) (a : ℤˣ) : g (scalar a) = scalar a := by
  simp [scalar]

noncomputable def changeSign (k : ℚ) (g : Γ) (x : Ω) : ℤˣ := by
  classical
  exact if g (root k x) = root k (g x) then 1 else -1

theorem root_transport (k : ℚ) (g : Γ) (x : Ω) :
    g (root k x) = scalar (changeSign k g x) * root k (g x) := by
  have h : g (root k x)^2 = root k (g x)^2 := by
    rw [← map_pow, root_square, root_square, map_sub, map_ratCast]
  unfold changeSign
  split
  · simp [scalar, *]
  · rename_i hn
    simpa [scalar] using (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hn

theorem sign_cocycle (k : ℚ) (g h : Γ) (x : Ω) :
    changeSign k (g*h) x = changeSign k g (h x) * changeSign k h x := by
  by_cases hx : x = (k : Ω)
  · subst x
    have hz : root k k = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      rw [root_square, sub_self]
    simp [changeSign, hz, AlgEquiv.mul_apply]
  have hn : root k ((g*h) x) ≠ 0 := by
    intro he
    have hd := root_square k ((g*h) x)
    rw [he, zero_pow (by decide)] at hd
    apply hx
    apply (g*h).injective
    rw [map_ratCast]
    exact sub_eq_zero.mp hd.symm
  apply scalar_inj
  apply mul_right_cancel₀ hn
  rw [← root_transport, scalar_mul]
  change g (h (root k x)) = _ * root k (g (h x))
  rw [root_transport k h, map_mul, fixed_scalar, root_transport]
  ring

noncomputable def child (m k : ℚ) (x : Ω) (i : ℤˣ) :=
  m + scalar i * root k x

theorem parent (m k : ℚ) (x : Ω) (i : ℤˣ) :
    quad (m : Ω) (k : Ω) (child m k x i) = x := by
  have hi : scalar i ^ 2 = 1 := by rw [sq, ← scalar_mul, Int.units_mul_self]; simp [scalar]
  unfold quad child
  rw [add_sub_cancel_left, mul_pow, hi, root_square]
  ring

theorem all_children (m k : ℚ) (x y : Ω) :
    quad (m : Ω) (k : Ω) y = x ↔ ∃ i, child m k x i = y := by
  constructor
  · intro h
    have hsq : (y-m)^2 = root k x^2 := by rw [root_square, ← h]; unfold quad; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · refine ⟨1, ?_⟩
      simp [child, scalar]
      linear_combination -he
    · refine ⟨-1, ?_⟩
      simp [child, scalar]
      linear_combination -he
  · rintro ⟨i, rfl⟩
    exact parent _ _ _ _

theorem child_transport (m k : ℚ) (g : Γ) (x : Ω) (i : ℤˣ) :
    g (child m k x i) = child m k (g x) (changeSign k g x * i) := by
  simp only [child, map_add, map_ratCast, map_mul, fixed_scalar, root_transport, scalar_mul]
  ring

noncomputable def portrait (m k : ℚ) : (n : ℕ) → Γ → Ω → W n
  | 0, _, _ => 1
  | n+1, g, x => (wreath n).symm
    ⟨changeSign k g x, fun i => portrait m k n g (child m k x i)⟩

theorem portrait_mul (m k : ℚ) (n : ℕ) (g h : Γ) (x : Ω) :
    portrait m k n (g*h) x = portrait m k n g (h x) * portrait m k n h x := by
  induction n generalizing x with
  | zero => simp [portrait]
  | succ n ih =>
    apply (wreath n).injective
    simp only [portrait, map_mul, MulEquiv.apply_symm_apply]
    apply EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext
    · exact sign_cocycle k g h x
    · funext i
      rw [mul_part]
      simp only [ih, child_transport]

noncomputable def action (m k a : ℚ) (n : ℕ) : Γ →* W n where
  toFun g := portrait m k n g a
  map_one' := by
    have h := portrait_mul m k n 1 1 a
    simp only [one_mul, AlgEquiv.one_apply] at h
    exact (mul_left_cancel (show portrait m k n 1 a * portrait m k n 1 a =
      portrait m k n 1 a * 1 by rw [mul_one, ← h]))
  map_mul' g h := by simpa using portrait_mul m k n g h a

noncomputable def label (m k : ℚ) : (n : ℕ) → Ω → Leaf n → Ω
  | 0, x, _ => x
  | n+1, x, v =>
    let p : ℤˣ × Leaf n := v
    label m k n (child m k x p.1) p.2

theorem actual_action (m k : ℚ) (n : ℕ) (g : Γ) (x : Ω) (v : Leaf n) :
    g (label m k n x v) = label m k n (g x) (move n (portrait m k n g x) v) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change ℤˣ × Leaf n at v
    rcases v with ⟨i, v⟩
    change g (label m k n (child m k x i) v) =
      label m k n (child m k (g x) (changeSign k g x * i))
        (move n (portrait m k n g (child m k x i)) v)
    rw [ih, child_transport]

theorem all_preimages (m k : ℚ) (n : ℕ) (x y : Ω) :
    (quad (m : Ω) (k : Ω))^[n] y = x ↔ ∃ v, label m k n x v = y := by
  induction n generalizing x with
  | zero => exact ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', all_children]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨v, hv⟩ := (ih _).mp hi.symm
      exact ⟨(i,v), hv⟩
    · rintro ⟨v, hv⟩
      change ℤˣ × Leaf n at v
      rcases v with ⟨i, v⟩
      exact ⟨i, ((ih (child m k x i)).mpr ⟨v, hv⟩).symm⟩

theorem regular (m k : ℚ) (n : ℕ) (x : Ω)
    (h : ∀ j < n, (quad (m : Ω) (k : Ω))^[j] k ≠ x) :
    Function.Injective (label m k n x) := by
  induction n generalizing x with
  | zero => exact fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
  | succ n ih =>
    intro u v e
    change ℤˣ × Leaf n at u v
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    have hc : child m k x i = child m k x j := by
      have ha := (all_preimages m k n (child m k x i) (label m k n (child m k x i) u)).mpr ⟨u,rfl⟩
      rw [show label m k n (child m k x i) u = label m k n (child m k x j) v from e] at ha
      exact ha.symm.trans ((all_preimages m k n (child m k x j) _).mpr ⟨v,rfl⟩)
    have hn : root k x ≠ 0 := by
      intro he
      have hz := root_square k x
      rw [he, zero_pow (by decide)] at hz
      exact h 0 (by omega) (sub_eq_zero.mp hz.symm).symm
    have hij := scalar_inj (mul_right_cancel₀ hn (add_left_cancel hc))
    subst j
    have eq : u = v := by
      apply ih (child m k x i) _ e
      intro l hl he
      apply h (l+1) (by omega)
      rw [Function.iterate_succ_apply', he, parent]
    exact congrArg (Prod.mk i) eq

end EffectivePCFAndArborealGalois.PreimageAction

#print axioms EffectivePCFAndArborealGalois.PreimageAction.root_square
#print axioms EffectivePCFAndArborealGalois.PreimageAction.scalar_inj
#print axioms EffectivePCFAndArborealGalois.PreimageAction.scalar_mul
#print axioms EffectivePCFAndArborealGalois.PreimageAction.fixed_scalar
#print axioms EffectivePCFAndArborealGalois.PreimageAction.root_transport
#print axioms EffectivePCFAndArborealGalois.PreimageAction.sign_cocycle
#print axioms EffectivePCFAndArborealGalois.PreimageAction.parent
#print axioms EffectivePCFAndArborealGalois.PreimageAction.all_children
#print axioms EffectivePCFAndArborealGalois.PreimageAction.child_transport
#print axioms EffectivePCFAndArborealGalois.PreimageAction.portrait_mul
#print axioms EffectivePCFAndArborealGalois.PreimageAction.actual_action
#print axioms EffectivePCFAndArborealGalois.PreimageAction.all_preimages
#print axioms EffectivePCFAndArborealGalois.PreimageAction.regular
