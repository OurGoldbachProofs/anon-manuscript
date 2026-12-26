import SelmerDescent.Quartic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Octic
open Finset

/-- Real discrete logarithm in the basis 3 on odd residues modulo 32. -/
def logOdd (x : ℤ) : ZMod 8 :=
  match (x % 32).toNat with
  | 1 | 31 => 0
  | 3 | 29 => 1
  | 9 | 23 => 2
  | 27 | 5 => 3
  | 17 | 15 => 4
  | 19 | 13 => 5
  | 25 | 7 => 6
  | _ => 7

lemma reduce (x : ℤ) : logOdd x = logOdd (x % 32) := by
  simp only [logOdd, Int.emod_emod]

set_option maxHeartbeats 2000000 in
lemma mult (x y : ℤ) (hx : x%2=1) (hy : y%2=1) :
    logOdd (x*y) = logOdd x + logOdd y := by
  have tab : ∀ a b : Fin 16, logOdd ((2*(a.val:ℤ)+1)*(2*(b.val:ℤ)+1)) =
      logOdd (2*(a.val:ℤ)+1) + logOdd (2*(b.val:ℤ)+1) := by decide
  let a : Fin 16 := ⟨(x%32).toNat/2,by omega⟩
  let b : Fin 16 := ⟨(y%32).toNat/2,by omega⟩
  have ax : x%32 = 2*(a.val:ℤ)+1 := by unfold a; simp only; omega
  have by' : y%32 = 2*(b.val:ℤ)+1 := by unfold b; simp only; omega
  rw [reduce (x*y),Int.mul_emod,← reduce,reduce x,reduce y,ax,by']
  exact tab a b

def correct (x : ℤ) : ℤ := if logOdd x = 3 ∨ logOdd x = 5 then 17*x else x

lemma unit (x : ℤ) (hx : x % 2 = 1) : correct x % 2 = 1 := by
  unfold correct
  split <;> omega

lemma corrected (x : ℤ) (hx : x % 2 = 1) :
    logOdd (correct x) = logOdd (correct (x%32)) := by
  have r : x%32%2 = 1 := by omega
  unfold correct
  rw [reduce x]
  split
  · rw [mult 17 x (by decide) hx, mult 17 _ (by decide) r, reduce x]
  · exact reduce x

set_option maxHeartbeats 1000000 in
lemma sign_bit (x q n : ℤ) (hq : q%16 = 9) (e : q = x*x + 16*n) :
    correct x % 2 = 1 ∧ logOdd (correct x) =
      ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 8) *
      ((if n%2 = 0 then 1 else -1 : ℤ) : ZMod 8) := by
  have hx := (Quartic.coordinate x q n hq e).1
  refine ⟨unit _ hx,?_⟩
  rw [corrected x hx]
  have t := Int.mul_emod x x 32
  have r : 0 ≤ x%32 := Int.emod_nonneg _ (by decide)
  have l : x%32 < 32 := Int.emod_lt_of_pos _ (by decide)
  generalize ht : x%32 = z at t r l
  interval_cases z <;> norm_num at t <;> first | omega | (split_ifs <;> first | omega | decide)

variable {ι : Type} (S : Finset ι) (x : ι → ℤ)

lemma product (h : ∀ i ∈ S, x i % 2 = 1) :
    (∏ i ∈ S, x i) % 2 = 1 ∧ logOdd (∏ i ∈ S, x i) = ∑ i ∈ S, logOdd (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; decide
  | @insert a S ha ih =>
    obtain ⟨u,v⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [prod_insert ha,sum_insert ha,mult _ _ (h a (mem_insert_self ..)) u,v]
    rw [Int.mul_emod,h a (mem_insert_self ..),u]
    exact ⟨rfl,rfl⟩

theorem criterion (q T : ℤ) (y : ι → ℤ) (hq : q%16 = 9)
    (eq : ∀ i ∈ S, q = x i * x i + 16 * y i)
    (count : T = 4 * ∑ i ∈ S, if y i % 2 = 0 then (1 : ℤ) else -1) :
    32 ∣ T ↔ logOdd (∏ i ∈ S, correct (x i)) = 0 := by
  have h (i : ι) (hi : i ∈ S) := sign_bit _ _ _ hq (eq i hi)
  rw [(product S (fun i => correct (x i)) (fun i hi => (h i hi).1)).2,
    sum_congr rfl (fun i hi => (h i hi).2), ← mul_sum,← Int.cast_sum]
  have u : ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 8) = 1 ∨
      ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 8) = -1 := by split <;> decide
  rcases u with e|e <;> rw [e] <;>
    simp only [one_mul,neg_mul,neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] <;> omega

end SelmerDescent.Octic
