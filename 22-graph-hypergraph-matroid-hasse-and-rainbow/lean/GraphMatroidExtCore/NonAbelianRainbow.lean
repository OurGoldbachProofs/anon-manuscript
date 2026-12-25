import GraphMatroidExtCore.LatticeCompression
import Mathlib.Tactic.Group

namespace GraphMatroidExt
open Function MulAction
variable {G : Type*} [Group G]

/-- We store the inverse of each output of the matching. -/
def passes (s : G →* G) (u : G → G) := Injective (fun x => s x / u x)

theorem rebase (s : G →* G) (u : G → G) (a b : G) :
    passes s (fun x => b * u (a * x)) ↔ passes s u := by
  have key (x : G) :
      s x / (b * u (a * x)) = s a⁻¹ * (s (a * x) / u (a * x)) * b⁻¹ := by
    rw [map_inv, map_mul, div_eq_mul_inv, div_eq_mul_inv]
    group
  unfold passes
  simp_rw [key]
  constructor
  · intro h x y eq
    apply (mul_left_cancel (a := a⁻¹))
    apply h
    simp only [mul_inv_cancel_left]
    rw [show s x / u x = s y / u y from eq]
  · intro h x y eq
    exact mul_left_cancel (h (mul_left_cancel (mul_right_cancel eq)))

variable (S : Set (G →* G))
def accepts (u : G → G) := ∀ s ∈ S, passes s u

abbrev Based := {u : G → G // u 1 = 1 ∧ accepts S u}

theorem unsplit [Finite G] :
    Nat.card {u // accepts S u} = Nat.card G * Nat.card (Based S) := by
  let e : {u // accepts S u} ≃ G × Based S := {
    toFun u := (u.val 1, ⟨fun x => (u.val 1)⁻¹ * u.val x, by simp, fun s hs => by
      simpa using (rebase s u.val 1 (u.val 1)⁻¹).mpr (u.property s hs)⟩)
    invFun t := ⟨fun x => t.1 * t.2.val x, fun s hs => by
      simpa using (rebase s t.2.val 1 t.1).mpr (t.2.property.2 s hs)⟩
    left_inv u := Subtype.ext (funext fun _ => mul_inv_cancel_left _ _)
    right_inv t := by
      apply Prod.ext
      · exact (congrArg (t.1 * ·) t.2.property.1).trans (mul_one _)
      · apply Subtype.ext
        funext x
        change (t.1 * t.2.val 1)⁻¹ * (t.1 * t.2.val x) = _
        rw [t.2.property.1,mul_one,inv_mul_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod]

def move (a : G) (u : Based S) : Based S :=
  ⟨fun x => (u.val a⁻¹)⁻¹ * u.val (a⁻¹ * x), by simp, fun s hs =>
    (rebase s u.val _ _).mpr (u.property.2 s hs)⟩

instance basedAction : MulAction G (Based S) where
  smul := move S
  one_smul u := Subtype.ext (funext fun x => by
    change (u.val (1 : G)⁻¹)⁻¹ * u.val (1⁻¹ * x) = _
    simp [u.property.1])
  mul_smul a b u := Subtype.ext (funext fun x => by
    change (u.val (a*b)⁻¹)⁻¹ * u.val ((a*b)⁻¹ * x) =
      ((u.val b⁻¹)⁻¹ * u.val (b⁻¹ * a⁻¹))⁻¹ * ((u.val b⁻¹)⁻¹ * u.val (b⁻¹ * (a⁻¹ * x)))
    rw [mul_inv_rev, ← mul_assoc b⁻¹]
    group)

abbrev HomPart := {f : G →* G // accepts S f}

def fixedToHom : fixedPoints G (Based S) ≃ HomPart S where
  toFun u := ⟨{
    toFun := u.val.val
    map_one' := u.val.property.1
    map_mul' := fun a b => by
      have h := congrFun (congrArg Subtype.val (mem_fixedPoints.mp u.property a⁻¹)) b
      change (u.val.val (a⁻¹)⁻¹)⁻¹ * u.val.val ((a⁻¹)⁻¹ * b) = u.val.val b at h
      rw [inv_inv a] at h
      exact inv_mul_eq_iff_eq_mul.mp h }, u.val.property.2⟩
  invFun f := ⟨⟨f.val, map_one _, f.property⟩, fun a => Subtype.ext (funext fun x => by
    change (f.val a⁻¹)⁻¹ * f.val (a⁻¹ * x) = _
    rw [map_mul, inv_mul_cancel_left])⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixedHomCongruence [Finite G] {p : ℕ} [Fact p.Prime] (h : IsPGroup p G) :
    Nat.card (Based S) ≡ Nat.card (HomPart S) [MOD p] := by
  rw [← Nat.card_congr (fixedToHom S)]
  exact h.card_modEq_card_fixedPoints _

theorem separate (s f : G →* G) :
    passes s f ↔ ∀ x, s x = f x → x = 1 := by
  constructor
  · intro h x he
    apply h
    simp [he]
  · intro h y x he
    change s y / f y = s x / f x at he
    apply inv_mul_eq_one.mp
    apply h
    rw [map_mul,map_mul,map_inv,map_inv]
    rw [inv_mul_eq_iff_eq_mul]
    calc
      s x = s x / f x * f x := (div_mul_cancel _ _).symm
      _ = s y * ((f y)⁻¹ * f x) := by rw [← he,div_eq_mul_inv,mul_assoc]

end GraphMatroidExt
