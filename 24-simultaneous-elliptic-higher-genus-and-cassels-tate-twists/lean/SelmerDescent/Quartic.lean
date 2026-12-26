import SelmerDescent.OrbitSign
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Quartic
open Finset OrbitSign

/-- Exponent of the real cyclotomic Artin map modulo sixteen in the basis 3. -/
def exponent (x : ℤ) : ZMod 4 :=
  let a := x % 16
  if a = 1 ∨ a = 15 then 0 else
  if a = 3 ∨ a = 13 then 1 else
  if a = 9 ∨ a = 7 then 2 else 3

lemma reduce (x : ℤ) : exponent x = exponent (x % 16) := by
  simp only [exponent,Int.emod_emod]

set_option maxHeartbeats 800000 in
lemma multiplicative (x y : ℤ) (hx : x%2 = 1) (hy : y%2 = 1) :
    exponent (x*y) = exponent x + exponent y := by
  have t : ∀ a b : Fin 8, exponent ((2*(a.val:ℤ)+1)*(2*(b.val:ℤ)+1)) =
      exponent (2*(a.val:ℤ)+1) + exponent (2*(b.val:ℤ)+1) := by decide
  let a : Fin 8 := ⟨(x%16).toNat/2,by omega⟩
  let b : Fin 8 := ⟨(y%16).toNat/2,by omega⟩
  have ax : x%16 = 2*(a.val:ℤ)+1 := by unfold a; simp only; omega
  have by' : y%16 = 2*(b.val:ℤ)+1 := by unfold b; simp only; omega
  rw [reduce (x*y),Int.mul_emod,← reduce,reduce x,reduce y,ax,by']
  exact t a b

variable {ι : Type} (S : Finset ι) (x : ι → ℤ)
lemma product (h : ∀ i ∈ S, x i % 2 = 1) :
    (∏ i ∈ S, x i) % 2 = 1 ∧ exponent (∏ i ∈ S, x i) = ∑ i ∈ S, exponent (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; decide
  | @insert a S ha ih =>
    obtain ⟨u,v⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [prod_insert ha,sum_insert ha,multiplicative _ _ (h a (mem_insert_self ..)) u,v]
    rw [Int.mul_emod,h a (mem_insert_self ..),u]
    exact ⟨rfl,rfl⟩

lemma coordinate (a q n : ℤ) (hq : q%16 = 9) (eq : q = a*a+16*n) :
    a%2 = 1 ∧ exponent a =
      ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 4) *
      ((if n%2 = 0 then 1 else -1 : ℤ) : ZMod 4) := by
  have e : a*a % 32 = (a%32)*(a%32)%32 := Int.mul_emod _ _ _
  have u : a*a % 32 = 9 ∨ a*a % 32 = 25 := by omega
  have v : (a*a % 32 = 9 ∧ (a%16 = 3 ∨ a%16 = 13)) ∨
      (a*a % 32 = 25 ∧ (a%16 = 5 ∨ a%16 = 11)) := by
    have r : 0 ≤ a%32 := Int.emod_nonneg _ (by decide)
    have l : a%32 < 32 := Int.emod_lt_of_pos _ (by decide)
    generalize ht : a%32 = t at e r l
    interval_cases t <;> norm_num at e <;> omega
  refine ⟨by omega,?_⟩
  simp only [exponent]
  split_ifs <;> first | omega | decide

/-- The normalized signed count on the branch with opposite special terms. -/
theorem criterion (q T : ℤ) (y : ι → ℤ) (hq : q%16 = 9)
    (eq : ∀ i ∈ S, q = x i * x i + 16 * y i)
    (count : T = 4 * ∑ i ∈ S, if y i % 2 = 0 then (1 : ℤ) else -1) :
    16 ∣ T ↔ exponent (∏ i ∈ S, x i) = 0 := by
  have h (i : ι) (hi : i ∈ S) := coordinate _ _ _ hq (eq i hi)
  rw [(product S x (fun i hi => (h i hi).1)).2,sum_congr rfl (fun i hi => (h i hi).2),
    ← mul_sum,← Int.cast_sum]
  have unit : ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 4) = 1 ∨
      ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 4) = -1 := by split <;> decide
  rcases unit with e|e <;> rw [e] <;>
    simp only [one_mul,neg_mul,neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] <;> omega

end SelmerDescent.Quartic
