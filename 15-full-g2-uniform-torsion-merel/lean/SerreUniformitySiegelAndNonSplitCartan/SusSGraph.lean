import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The first projection is a parametrization, including over rings with zero divisors. -/
def graphParam (f : V →ₗ[R] W) : V ≃ f.graph where
  toFun x := ⟨(x, f x), (f.mem_graph_iff _).2 rfl⟩
  invFun z := z.1.1
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl ((f.mem_graph_iff _).1 z.2).symm)

theorem graphCard (f : V →ₗ[R] W) : Nat.card f.graph = Nat.card V :=
  (Nat.card_congr (graphParam f)).symm

theorem graphPlaneCard (n : ℕ) [Module (ZMod n) W] (f : (ZMod n × ZMod n) →ₗ[ZMod n] W) :
    Nat.card f.graph = n ^ 2 := by
  rw [graphCard, Nat.card_prod, Nat.card_zmod, sq]

theorem graphRankCard (n g : ℕ) [Module (ZMod n) W] (f : (Fin (2 * g) → ZMod n) →ₗ[ZMod n] W) :
    Nat.card f.graph = n ^ (2 * g) := by
  rw [graphCard, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem graphInjective : Function.Injective (LinearMap.graph (R := R) (M := V) (M₂ := W)) := by
  intro f g h
  ext x
  have hx : (x, f x) ∈ f.graph := (f.mem_graph_iff _).2 rfl
  rw [h] at hx
  exact (g.mem_graph_iff _).1 hx

theorem graphStable (f : V →ₗ[R] W) (s : V → V) (t : W → W) :
    (∀ z ∈ f.graph, (s z.1, t z.2) ∈ f.graph) ↔ ∀ x, t (f x) = f (s x) := by
  constructor
  · exact fun h x => (f.mem_graph_iff _).1 (h (x, f x) ((f.mem_graph_iff _).2 rfl))
  · intro h z hz
    rw [f.mem_graph_iff] at hz ⊢
    simp only [hz, h]

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
