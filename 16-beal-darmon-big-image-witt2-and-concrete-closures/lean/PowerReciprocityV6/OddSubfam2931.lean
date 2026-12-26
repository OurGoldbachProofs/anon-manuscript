import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

namespace CongruenceObstruction
open OddHilbert

def example29 : Entry := ⟨925943,758050,28,7,0⟩

theorem unique29 : singleClass 29 := by decide +kernel

theorem sign29 :
    squarePower 29 example29.q (base 29 example29.q example29.t) 560
      (exponent 29 example29) = monomial 29 22 := by decide +kernel

theorem obstruction29 :
    example29.q.Prime ∧ example29.t ^ 29 % example29.q = 2 ∧
    forced 29 example29.q ∧ ¬fieldLog 29 example29 0 := by
  refine ⟨by norm_num [example29], by decide, forceZero unique29 (by decide), ?_⟩
  rintro ⟨hQ, hl⟩
  let : Fact example29.q.Prime := ⟨hQ⟩
  obtain ⟨_,ζ,h,e,he,hs⟩ := hl
  have w := weighted_eval (a := example29) h (by decide) (by decide) (by decide +kernel) e he
  have hf : exponent 29 example29 < 2^560 := by decide +kernel
  rw [← squarePower_eval h (by decide) _ 560 _ hf, sign29,
      monomial_eval (by decide : 22 < 29), ← reduceIndex h ((indices 29).map e).sum,
      hs, Nat.mul_zero, Nat.zero_mod, pow_zero] at w
  exact h.pow_ne_one_of_pos_of_lt (by decide : 22 ≠ 0) (by decide) w

theorem family29 {q : ℕ} (hq : q ≡ 2 [MOD 841]) :
    forced 29 q ∧ example29.q ≡ 2 [MOD 841] :=
  ⟨forceZero unique29 (hq.pow _), by decide⟩

def example31 : Entry := ⟨154723,100326,5,9,0⟩

theorem unique31 : singleClass 31 := by decide +kernel

theorem sign31 : valid 31 2 example31 := by decide +kernel

theorem obstruction31 : direct 31 example31 := by
  refine direct_of_valid unique31 (by norm_num [example31]) ?_ ?_ ?_ sign31 ?_
  all_goals decide +kernel

theorem family31 {q : ℕ} (hq : q ≡ 2 [MOD 961]) :
    forced 31 q ∧ example31.q ≡ 2 [MOD 961] :=
  ⟨forceZero unique31 (hq.pow _), by decide⟩

#print axioms unique29
#print axioms sign29
#print axioms obstruction29
#print axioms family29
#print axioms unique31
#print axioms sign31
#print axioms obstruction31
#print axioms family31
end CongruenceObstruction
