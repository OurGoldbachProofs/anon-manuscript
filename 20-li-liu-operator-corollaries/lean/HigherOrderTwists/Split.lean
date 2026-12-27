import HigherOrderTwists.Units
import HigherOrderTwists.Archimedean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace Split
variable {A V : Type} [AddCommGroup A] [AddCommGroup V]

/-- Old conditions on the relaxed global space. The fresh restriction
is expressed in valuation and unit coordinates. -/
def Full (old : A → Prop) (v u : A →+ V) (graph : V →+ V) (a : A) : Prop :=
  old a ∧ u a = graph (v a)

def Normal (old : A → Prop) (v : A →+ V) (a : A) : Prop := old a ∧ v a = 0

theorem reciprocity (old : A → Prop) (v u : A →+ V) (pair : V → V → Prop)
    (nd : ∀ x, (∀ y, pair x y) → x=0)
    (orth : ∀ a, old a → v a=0 → ∀ y, pair (u a) y) :
    ∀ a, Normal old v a → u a=0 :=
  fun a h => nd _ (orth a h.1 h.2)

def normalize (old : A → Prop) (v u : A →+ V)
    (T : V →+ A) (graph : V →+ V)
    (split : ∀ z, v (T z)=z) (units : ∀ z, u (T z)=graph z)
    (stable : ∀ a z, old (a + T z) ↔ old a)
    (recip : ∀ a, Normal old v a → u a=0) :
    {a // Full old v u graph a} ≃ {a // Normal old v a} × V where
  toFun x :=
    (⟨x.val + T (-v x.val), (stable _ _).mpr x.property.1, by simp [split]⟩, v x.val)
  invFun y :=
    ⟨y.1.val + T y.2, (stable _ _).mpr y.1.property.1, by
      rw [map_add,map_add,recip _ y.1.property,y.1.property.2,units,split,zero_add,zero_add]⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      simp [split,y.1.property.2]
    · simp [split,y.1.property.2]

theorem class_floor {g c e rank rows : ℕ} (cols : e + rank = (2*g)*(rows+c))
    (bound : rank ≤ 2*g*rows) : 2*g*c ≤ e := by
  rw [Nat.mul_add] at cols
  omega

theorem residual_wall {g c e rank rows : ℕ} (genus : 0 < g) (left : 0 < c)
    (cols : e + rank = (2*g)*(rows+c)) (bound : rank ≤ 2*g*rows) : 2 ≤ e := by
  have := class_floor cols bound
  have hh := Nat.mul_le_mul (show 2 ≤ 2*g by omega) (show 1 ≤ c by omega)
  omega

theorem auxiliary_gain {k c m b e : ℕ} (base : m=b+c)
    (drop : e+k=b+c) : e=m-k := by omega

end Split

end HigherOrderTwists
