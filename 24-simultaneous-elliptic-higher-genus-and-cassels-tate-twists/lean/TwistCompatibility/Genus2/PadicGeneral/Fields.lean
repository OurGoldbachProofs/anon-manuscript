import TwistCompatibility.Genus2.PadicGeneral.Witness

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix hiding J
open Local.Orbit (Congruent form nilReps tally)

namespace Residue
variable {K : Type} [Field K] [Fintype K]

def sign (x : K) : 𝔽 := if IsSquare x then 0 else 1

theorem sign_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    sign (a*b) = sign a + sign b := by
  simp only [sign, ← quadraticChar_one_iff_isSquare (mul_ne_zero ha hb),
    ← quadraticChar_one_iff_isSquare ha, ← quadraticChar_one_iff_isSquare hb, map_mul]
  rcases quadraticChar_dichotomy ha with h|h <;>
    rcases quadraticChar_dichotomy hb with k|k <;> rw [h,k] <;> decide +kernel

theorem sign_zero (a : K) : sign a = 0 ↔ IsSquare a := by simp [sign]

theorem same_sign {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    sign a = sign b ↔ ∃ v, a = b*v^2 := by
  rw [← CharTwo.add_eq_zero,← sign_mul ha hb,sign_zero,isSquare_iff_exists_sq]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v/b,?_⟩
    field_simp
    exact hv
  rintro ⟨v,hv⟩
  exact ⟨b*v,by rw [hv]; ring⟩

theorem exactly_two (hk : ringChar K ≠ 2) :
    Function.Surjective (fun a : Kˣ => sign (a : K)) := by
  obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare (F := K) hk
  have hn : v ≠ 0 := fun h => hv (h ▸ IsSquare.zero)
  intro t
  rcases (by decide +kernel : ∀ t : 𝔽, t = 0 ∨ t = 1) t with rfl|rfl
  · exact ⟨1,by simp [sign]⟩
  exact ⟨Units.mk0 v hn,ite_eq_right hv⟩

/-- A finite field has no nontrivial valuation bit. -/
theorem valuation_trivial (v : Kˣ → ℤ) (hm : ∀ a b, v (a*b) = v a + v b) (a : Kˣ) :
    v a = 0 := by
  have h1 : v 1 = 0 := by have h := hm 1 1; rw [one_mul] at h; omega
  have he (n : ℕ) : v (a^n) = (n : ℤ) * v a := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ,hm,ih,Nat.cast_succ,add_mul,one_mul]
  have h := he (orderOf a)
  rw [pow_orderOf_eq_one,h1] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (orderOf_pos a).ne')

theorem no_full_graph (s : Set (Fiber 2)) (h : ∀ w ∈ s, w 0 = 0) (A : Mat) :
    ¬ ∀ w, w ∈ s ↔ w 1 = A *ᵥ w 0 := by
  intro he
  let v : V := ![1,0,0,0]
  have hv : v = 0 := h ![v,A *ᵥ v] ((he _).mpr rfl)
  exact one_ne_zero (congrFun hv 0)

end Residue

def rationalRhs (k : Fin 4) (x : ℚ) : ℚ := 5 * ∏ i, (x - (examples k i : ℚ))
attribute [local instance] fivePrime

theorem rational_model (k : Fin 4) (x : ℚ) :
    (rationalRhs k x : ℚ_[5]) = rhs (curve k) 5 (x : ℚ_[5]) := by
  simp [rationalRhs,rhs,curve,embedRoots,Fin.prod_univ_succ]

theorem rational_separable (k : Fin 4) :
    Function.Injective (fun i => (examples k i : ℚ)) := by
  intro i j he
  apply (checked_roots k).1
  have h : examples k i = examples k j := Int.cast_injective (α := ℚ) he
  exact congrArg (fun t : ℤ => (t : ℚ_[5])) h

end TwistCompatibility.Genus2.PadicGeneral
