import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 47000000
set_option exponentiation.threshold 4096

namespace CongruenceAtThirtySeven
open OddHilbert

def example37 : Entry := ⟨5099527,817633,36,35,0⟩

theorem unique37 : singleClass 37 := by decide +kernel

theorem sign37 :
    squarePower 37 example37.q (base 37 example37.q example37.t) 816
      (exponent 37 example37) = monomial 37 2 := by decide +kernel

theorem obstruction37 :
    example37.q.Prime ∧ example37.t ^ 37 % example37.q = 2 ∧
    forced 37 example37.q ∧ ¬fieldLog 37 example37 0 := by
  refine ⟨by norm_num [example37], by decide, forceZero unique37 (by decide), ?_⟩
  rintro ⟨hQ, hl⟩
  let : Fact example37.q.Prime := ⟨hQ⟩
  obtain ⟨_,ζ,h,e,he,hs⟩ := hl
  have w := weighted_eval (a := example37) h (by decide) (by decide) (by decide +kernel) e he
  have hf : exponent 37 example37 < 2^816 := by decide +kernel
  rw [← squarePower_eval h (by decide) _ 816 _ hf, sign37,
      monomial_eval (by decide : 2 < 37), ← reduceIndex h ((indices 37).map e).sum,
      hs, Nat.mul_zero, Nat.zero_mod, pow_zero] at w
  exact h.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide) w

theorem family37 {q : ℕ} (hq : q ≡ 2 [MOD 1369]) :
    forced 37 q ∧ example37.q ≡ 2 [MOD 1369] :=
  ⟨forceZero unique37 (hq.pow _), by decide⟩

#print axioms unique37
#print axioms sign37
#print axioms obstruction37
#print axioms family37
end CongruenceAtThirtySeven
