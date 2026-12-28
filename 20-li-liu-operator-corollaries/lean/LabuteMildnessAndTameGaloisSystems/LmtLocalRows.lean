import LabuteMildnessAndTameGaloisSystems.LmtPrimeSupply

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {I G : Type} [Group G]

def Rows (x y : I → G) (q : I → ℕ) : Prop :=
  ∀ i, y i * x i * (y i)⁻¹ = x i ^ q i

theorem power_row (x : G) {q D : ℕ} (hq : q ≡ 1 [MOD D]) (h : x^D = 1) :
    (1:G) * x * 1⁻¹ = x ^ q := by
  rw [pow_eq_pow_of_modEq hq h,pow_one,one_mul,inv_one,mul_one]

theorem tame_local [Fintype I] [Finite G] (x : I → G) (p : ℕ) (hp : 0 < p) :
    ∃ q : I → ℕ, TameTuple p q ∧ Rows x (fun _ => 1) q := by
  obtain ⟨q,hq,h⟩ := distinct_primes I p (Nat.card G) hp Nat.card_pos
  exact ⟨q,hq,fun i => power_row _ (h i) pow_card_eq_one'⟩

theorem row_abelian {A : Type} [CommGroup A] (f : G →* A) {x y : I → G}
    {q : I → ℕ} (h : Rows x y q) (i : I) : f (x i) = f (x i) ^ q i := by
  have he := congrArg f (h i)
  rw [map_mul,map_mul,map_inv,map_pow,mul_comm (f (y i)),mul_assoc,mul_inv_cancel,mul_one] at he
  exact he

end LabuteMildnessAndTameGaloisSystems

end
