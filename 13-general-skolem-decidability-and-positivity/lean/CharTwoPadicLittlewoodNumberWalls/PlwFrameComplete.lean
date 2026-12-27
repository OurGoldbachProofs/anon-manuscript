module

public import CharTwoPadicLittlewoodNumberWalls.PlwFrameOuter
public import CharTwoPadicLittlewoodNumberWalls.PlwFrameShape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! Endpoint equations and the complete frame rule. -/

namespace Plw

variable {K : Type*} [Field K] {S : ℤ → K} {n : ℤ} {d k : ℕ}

theorem crossPrevious (S : ℤ → K) (d : ℕ) (n : ℤ) :
    wall S d n ^ 2 = previous S d n * wall S (d+1) n + wall S d (n-1) * wall S d (n+1) := by
  cases d with
  | zero => simp [previous]
  | succ d => simpa [previous] using cross S d n

theorem normalizeCross {A L M E G : K} (ha : A ≠ 0) (h : A^2 = E*L + G*M) :
    L/A*(E/A) + M/A*(G/A) = 1 := by
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, mul_comm L, mul_comm M,
    ← h, sq, div_self (mul_ne_zero ha ha)]

theorem outerStart (h : CappedRun S d n k) : OuterLaw S d n k 0 := by
  have h₀ : wall S d n ≠ 0 := by simpa [edgeA] using (geomTop h.1 h.2.1 0 (by omega)).1
  have h₁ : wall S (d+k+1) (n+k+1) ≠ 0 := by
    simpa [edgeC, ← add_assoc] using (geomRight h 0 (by omega)).1
  have e := normalizeCross h₀ (crossPrevious S d n)
  have f := normalizeCross h₁ (cross S (d+k) (n+k+1))
  rw [add_sub_cancel_right] at f
  unfold OuterLaw
  simp only [ratio, edgeA, edgeB, edgeC, edgeD, edgeE, edgeF, edgeG, edgeH,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
    add_zero, ← add_assoc, pow_zero, one_mul]
  rw [e, ← f]
  ring

theorem endpointNormalize {A L M E G Q R P W : K} (ha : A ≠ 0)
    (h : A^2 = E*L + M*G) (hl : A = L*R) (hm : A = M*P) (he : W*P = Q*R) :
    Q*(E/A) + W*(G/A) = Q*R := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff ha]
  apply mul_right_cancel₀ ha
  linear_combination -Q*R*h + Q*E*hl + W*G*hm + M*G*he

theorem outerEnd (h : CappedRun S d n k) : OuterLaw S d n k (k+1) := by
  let P := ratio (edgeA S d n)
  let Q := ratio (edgeB S d n)
  let R := ratio (edgeC S d n k)
  let T := ratio (edgeD S d n k)
  let w := (-1 : K)^k
  have comp : w * T * P = Q * R := by
    rw [mul_assoc, mul_comm T]
    change w * (ratio (edgeA S d n) * ratio (edgeD S d n k)) = _
    rw [ratioLaw h]
    unfold w
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  have comp' : w * P * T = R * Q := by rw [mul_right_comm, comp, mul_comm]
  have ht : wall S d (n+k+1) ≠ 0 := by
    simpa [edgeA, ← add_assoc] using (geomTop h.1 h.2.1 (k+1) le_rfl).1
  have hb : wall S (d+k+1) n ≠ 0 := by
    simpa [edgeB, ← add_assoc] using (geomLeft h (k+1) le_rfl).1
  have a : wall S d (n+k+1) = wall S d (n+k) * P := by
    simpa [edgeA, ← add_assoc] using geometricStep (geomTop h.1 h.2.1) k le_rfl
  have c : wall S d (n+k+1) = wall S (d+1) (n+k+1) * R := by
    simpa [edgeC, show k+1-k = 1 by omega] using geometricStep (geomRight h) k le_rfl
  have bb : wall S (d+k+1) n = wall S (d+k) n * Q := by
    simpa [edgeB, ← add_assoc] using geometricStep (geomLeft h) k le_rfl
  have dd : wall S (d+k+1) n = wall S (d+k+1) (n+1) * T := by
    simpa [edgeD, show k+1-k = 1 by omega] using geometricStep (geomBottom h) k le_rfl
  have t := crossPrevious S d (n+k+1)
  rw [add_sub_cancel_right] at t
  have u := cross S (d+k) n
  rw [mul_comm (wall S (d+k) n), mul_comm (wall S (d+k+1) (n-1))] at u
  have g := endpointNormalize ht t c a comp
  have f := endpointNormalize hb u bb dd comp'
  unfold OuterLaw
  change Q * _ + (-1 : K)^(k+1) * P * _ = R * _ + (-1 : K)^(k+1) * T * _
  rw [pow_succ]
  simp only [edgeA, edgeB, edgeC, edgeD, edgeE, edgeF, edgeG, edgeH,
    Nat.sub_self, Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, ← add_assoc]
  unfold w at g f
  linear_combination g - f

theorem outerFrame (h : CappedRun S d n k) (i : ℕ) (hi : i ≤ k+1) :
    OuterLaw S d n k i := by
  by_cases h₀ : i = 0
  · rw [h₀]
    exact outerStart h
  by_cases h₁ : i = k+1
  · rw [h₁]
    exact outerEnd h
  exact outerInterior h (b := k+1-i) (by omega) (by omega) (by omega)

/-- Square shape and both frame identities for any finite component. -/
theorem componentFrames {C : Set (ℕ × ℤ)} (hc : ZeroComponent S C) (hf : C.Finite) :
    ∃ d n k, 0 < k ∧ C = square d n k ∧
      Geometric (edgeA S d n) k ∧ Geometric (edgeB S d n) k ∧
      Geometric (edgeC S d n k) k ∧ Geometric (edgeD S d n k) k ∧
      ratio (edgeA S d n) * ratio (edgeD S d n k) =
        (-1 : K)^k * ratio (edgeB S d n) * ratio (edgeC S d n k) ∧
      ∀ i ≤ k+1, edgeA S d n i * edgeD S d n k i =
        (-1 : K)^(k*i) * edgeB S d n i * edgeC S d n k i ∧ OuterLaw S d n k i := by
  obtain ⟨d,n,k,h,e⟩ := finiteComponentSquare hc hf
  exact ⟨d,n,k,h.1,e,geomTop h.1 h.2.1,geomLeft h,geomRight h,geomBottom h,
    ratioLaw h,fun i hi => ⟨innerFrame h i hi, outerFrame h i hi⟩⟩

end Plw
