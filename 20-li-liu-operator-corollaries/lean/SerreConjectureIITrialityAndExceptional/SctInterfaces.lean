import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.Interfaces

variable {T A : Type} [AddCommGroup A]

theorem gcdKills (x : A) (m n : ℕ) (a : m • x = 0) (b : n • x = 0) :
    Nat.gcd m n • x = 0 := by
  rw [← natCast_zsmul x, Nat.gcd_eq_gcd_ab, add_smul, mul_comm (m : ℤ),
    mul_comm (n : ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, a,b,
    smul_zero,smul_zero,zero_add]

structure Transfer (T A : Type) [AddCommGroup A] where
  point : T
  defect : T → A
  detects : ∀ x, defect x = 0 → x = point
  splits : ℕ → T → Prop
  restrict : ℕ → A → A
  corestrict : ℕ → A → A
  vanish : ∀ n x, splits n x → restrict n (defect x) = 0
  zero : ∀ n, corestrict n 0 = 0
  formula : ∀ n a, corestrict n (restrict n a) = n • a

def Packet (D : Transfer T A) (x : T) (d : ℕ) : Prop :=
  ∃ parts : List ℕ, parts.sum = d ∧ ∀ j ∈ parts, D.splits j x

theorem packetKills (D : Transfer T A) (x : T) (d : ℕ) (h : Packet D x d) :
    d • D.defect x = 0 := by
  obtain ⟨l,rfl,h⟩ := h
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,add_smul,← D.formula,D.vanish a x (h _ List.mem_cons_self),D.zero,
      zero_add]
    exact ih (fun j hj => h _ (List.mem_cons_of_mem a hj))

theorem descent (D : Transfer T A) (x : T) (a b c : ℕ)
    (g : Nat.gcd (Nat.gcd a b) c = 1)
    (p : Packet D x a) (q : Packet D x b) (r : Packet D x c) : x = D.point := by
  have t := gcdKills (D.defect x) _ _
    (gcdKills _ _ _ (packetKills D x a p) (packetKills D x b q)) (packetKills D x c r)
  rw [g, one_smul] at t
  exact D.detects x t

structure CubicDescent (T G : Type) [Group G] where
  point : T
  split : T → Prop
  theta : G ≃* G
  period : ∀ b, theta (theta (theta b)) = b
  transport : T → G
  cocycle : ∀ x, split x →
    transport x * theta (transport x) * theta (theta (transport x)) = 1
  descend : ∀ x, split x → ∀ b, transport x = b⁻¹ * theta b → x = point

variable {G : Type} [Group G]

theorem triality (D : CubicDescent T G) (x : T) (split : D.split x)
    (lang : ∀ a, a * D.theta a * D.theta (D.theta a) = 1 → ∃ b, a = b⁻¹ * D.theta b) :
    x = D.point := by
  obtain ⟨b,h⟩ := lang _ (D.cocycle x split)
  exact D.descend x split b h

theorem normOfBoundary (D : CubicDescent T G) (b : G) :
    let a := b⁻¹ * D.theta b
    a * D.theta a * D.theta (D.theta a) = 1 := by
  simp only [map_mul,map_inv,D.period]
  group

theorem cyclicGap : ∃ a : ZMod 3, a + a + a = 0 ∧ ¬ ∃ b, a = -b + b := by
  exact ⟨1,by decide,by simp⟩

theorem rostReduction (neutral : T) (R : T → A) (vanish : ∀ a : A, a = 0)
    (kernel : ∀ t, R t = 0 → t = neutral) (t : T) : t = neutral :=
  kernel t (vanish (R t))

end SerreConjectureIITrialityAndExceptional.Interfaces
