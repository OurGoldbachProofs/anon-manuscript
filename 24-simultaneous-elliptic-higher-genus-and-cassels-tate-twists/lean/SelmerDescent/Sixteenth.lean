import SelmerDescent.Octic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Sixteenth
open Finset

/-- Real discrete logarithm in the basis 3 on odd residues modulo 64. -/
def logOdd (x : ℤ) : ZMod 16 :=
  match (x % 64).toNat with
  | 1 | 63 => 0
  | 3 | 61 => 1
  | 9 | 55 => 2
  | 27 | 37 => 3
  | 17 | 47 => 4
  | 51 | 13 => 5
  | 25 | 39 => 6
  | 11 | 53 => 7
  | 33 | 31 => 8
  | 35 | 29 => 9
  | 41 | 23 => 10
  | 59 | 5 => 11
  | 49 | 15 => 12
  | 19 | 45 => 13
  | 57 | 7 => 14
  | _ => 15

lemma reduce (x : ℤ) : logOdd x = logOdd (x % 64) := by
  simp only [logOdd, Int.emod_emod]

set_option maxHeartbeats 9000000 in
lemma mult (x y : ℤ) (hx : x%2=1) (hy : y%2=1) :
    logOdd (x*y) = logOdd x + logOdd y := by
  have tab : ∀ a b : Fin 32, logOdd ((2*(a.val:ℤ)+1)*(2*(b.val:ℤ)+1)) =
      logOdd (2*(a.val:ℤ)+1) + logOdd (2*(b.val:ℤ)+1) := by decide
  let a : Fin 32 := ⟨(x%64).toNat/2,by omega⟩
  let b : Fin 32 := ⟨(y%64).toNat/2,by omega⟩
  have ax : x%64 = 2*(a.val:ℤ)+1 := by unfold a; simp only; omega
  have by' : y%64 = 2*(b.val:ℤ)+1 := by unfold b; simp only; omega
  rw [reduce (x*y),Int.mul_emod,← reduce,reduce x,reduce y,ax,by']
  exact tab a b

/-- The first multiplier lifts the sign modulo 32, the second modulo 64. -/
def correct (x : ℤ) : ℤ :=
  let y := Octic.correct x
  if logOdd y = 7 ∨ logOdd y = 9 then 33*y else y

lemma unit (x : ℤ) (hx : x % 2 = 1) : correct x % 2 = 1 := by
  have h := Octic.unit x hx
  unfold correct
  dsimp only
  split <;> omega

lemma corrected (x : ℤ) (hx : x % 2 = 1) :
    logOdd (correct x) = logOdd (correct (x%64)) := by
  have a := Octic.unit x hx
  have b := Octic.unit (x%64) (by omega)
  have e : Octic.correct x % 64 = Octic.correct (x%64) % 64 := by
    have h : Octic.logOdd x = Octic.logOdd (x%64) := by
      rw [Octic.reduce x,Octic.reduce (x%64),show x%64%32 = x%32 by omega]
    unfold Octic.correct
    rw [h]
    split <;> omega
  have f : logOdd (Octic.correct x) = logOdd (Octic.correct (x%64)) := by
    rw [reduce (Octic.correct x),reduce (Octic.correct (x%64)),e]
  unfold correct
  dsimp only
  rw [f]
  split
  · rw [mult _ _ (by decide) a,mult _ _ (by decide) b,f]
  · exact f

lemma kernel_iff (x : ℤ) (hx : x % 2 = 1) :
    logOdd x = 0 ↔ x % 64 = 1 ∨ x % 64 = 63 := by
  have t : ∀ i : Fin 32, logOdd (2*(i.val:ℤ)+1) = 0 ↔
      2*(i.val:ℤ)+1 = 1 ∨ 2*(i.val:ℤ)+1 = 63 := by decide
  let i : Fin 32 := ⟨(x%64).toNat/2,by omega⟩
  have h : x%64 = 2*(i.val:ℤ)+1 := by unfold i; simp only; omega
  rw [reduce x,h]
  exact t i

set_option maxHeartbeats 4000000 in
lemma sign_bit (x q n : ℤ) (hq : q%16 = 9) (e : q = x*x + 16*n) :
    correct x % 2 = 1 ∧ logOdd (correct x) =
      ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 16) *
      ((if n%2 = 0 then 1 else -1 : ℤ) : ZMod 16) := by
  have hx := (Quartic.coordinate x q n hq e).1
  refine ⟨unit _ hx,?_⟩
  rw [corrected x hx]
  have t := Int.mul_emod x x 64
  have r : 0 ≤ x%64 := Int.emod_nonneg _ (by decide)
  have l : x%64 < 64 := Int.emod_lt_of_pos _ (by decide)
  generalize ht : x%64 = z at t r l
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
    64 ∣ T ↔ (∏ i ∈ S, correct (x i)) % 64 = 1 ∨ (∏ i ∈ S, correct (x i)) % 64 = 63 := by
  have h (i : ι) (hi : i ∈ S) := sign_bit _ _ _ hq (eq i hi)
  rw [← kernel_iff _ (product S (fun i => correct (x i)) (fun i hi => (h i hi).1)).1,
    (product S (fun i => correct (x i)) (fun i hi => (h i hi).1)).2,
    sum_congr rfl (fun i hi => (h i hi).2), ← mul_sum,← Int.cast_sum]
  have u : ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 16) = 1 ∨
      ((if q%32 = 9 then 1 else -1 : ℤ) : ZMod 16) = -1 := by split <;> decide
  rcases u with e|e <;> rw [e] <;>
    simp only [one_mul,neg_mul,neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] <;> omega

end SelmerDescent.Sixteenth
