import CondensedDeep.IdentityApprox
import CondensedDeep.IdentityFamily
import CondensedDeep.IdentityRead
import CondensedDeep.IdentityTailAny
import CondensedDeep.IdentityError

/-! Unconditional upper bound for the half-nuclear identity exponent. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
open Module Finset
open CondensedAnalytic.OperatorIdeals
namespace CondensedDeep.Identity
open Grass
open scoped Classical

def mainCost (r : ℕ) := Descent.factor (r+1) * Approx.multiplier r
def constant (r : ℕ) := 2 * (mainCost r + ((r:ℝ)^2+1)^2*Varying.spill (Limit.width r) r)

theorem finite {r q : ℕ} [Fact q.Prime] (hr : 1 ≤ r) (hq : 11 ≤ q)
    (hsize : 4*r ≤ q) (hbig : 2*(2*r+1)^8 < q) :
    C3.HalfCost (C3.eye (ι := Fin (Limit.dim r) → ZMod q))
      (constant r * (q:ℝ)^(Limit.dim r + Limit.width r + 32)) := by
  let V := Fin (2*r) → ZMod q
  let G := Fin (Limit.dim r) → ZMod q
  have hv : finrank (ZMod q) V = 2*r := by simp [V]
  have hn : Fintype.card G = q^Limit.dim r := by simp [G,ZMod.card]
  have hq' : 3 ≤ q := by omega
  obtain ⟨A,_,hs⟩ := family q G V (by rw [hv]; omega) r
  rw [hv] at hs
  let C (i j : G) := (invariantSpaces r (A i-A j)).card
  let H := Fintype.card (Spaces q V r)
  have hH : q^(r^2) ≤ H := spaces_lower hq' hv
  have hH' : H ≤ 2*q^(r^2) := by
    have h := subspace_count hq' hv (show r ≤ 2*r by omega)
    rw [Nat.card_eq_fintype_card,show 2*r-r = r by omega,← pow_two] at h
    exact h
  have he (i : G) : C i i = H := by unfold C; rw [sub_self,count_diag]
  have hc (i j : G) : C i j ≤ H := count_upper _ _
  have hm := Approx.approximate (fun i => A i) hq hr hv
  rw [mean_collision,hn,Nat.cast_pow] at hm
  have hm' : C3.HalfCost (fun i j => (C i j:ℝ)/H)
      (mainCost r * (q:ℝ)^(Limit.dim r + Limit.width r + 32)) := by
    refine hm.mono ?_
    have hp := Descent.factor_nn (r+1)
    have hu := Approx.multiplier_nn r
    have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    unfold mainCost
    rw [pow_add,pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq₁)) (by positivity))
    exact le_of_eq (by ring)
  have hs' (j : G) (b : ℕ) : ((univ.erase j).filter
      (fun i => b ≤ C i j)).card * b^3 ≤ 2*(2*r+1)^8 * Fintype.card G := by
    convert! hs j b using 1
    congr 2
    ext x
    simp [C]
  have h := correct_error hq hH hH' he hc hm'
    (fun t ht => Varying.tail_cost (w := Limit.width r) hq hbig hn hH hs' t ht)
  refine h.mono ?_
  exact le_of_eq (by unfold constant Varying.dim Limit.dim; ring)

theorem exponent_upper : C3.exponent ≤ 1148/713 := by
  apply Limit.exponent_le
  intro r hr
  refine ⟨constant r,fun q hq hq' hs hb => ?_⟩
  let _ : Fact q.Prime := ⟨hq⟩
  exact C3.N_upper (by simp [ZMod.card]) (finite hr hq' hs hb)

theorem new_range : (3:ℝ)/2 ≤ C3.exponent ∧ C3.exponent ≤ 1148/713 ∧
    C3.exponent < 29/18 :=
  ⟨C3.new_range.1,exponent_upper,exponent_upper.trans_lt (by norm_num)⟩

end CondensedDeep.Identity
