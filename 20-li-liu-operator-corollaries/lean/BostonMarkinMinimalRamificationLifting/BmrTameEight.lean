import BostonMarkinMinimalRamificationLifting.BmrLocalRows
import BostonMarkinMinimalRamificationLifting.BmrLocalProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

abbrev Eight := Multiplicative (ZMod 4 × ZMod 2)

def eightPair : Bool → Eight
  | false => Multiplicative.ofAdd (0,1)
  | true => Multiplicative.ofAdd (1,0)

theorem eight_generated : Subgroup.closure (Set.range eightPair) = ⊤ := by
  let H := Subgroup.closure (Set.range eightPair)
  have h (i : Bool) : eightPair i ∈ H := Subgroup.subset_closure (Set.mem_range_self i)
  have table8 : ∀ a : ZMod 4, ∀ b : ZMod 2, Multiplicative.ofAdd (a,b) =
      (eightPair true)^a.val * (eightPair false)^b.val := by decide +kernel
  rw [eq_top_iff]
  intro g _
  have he : g = _ := table8 g.toAdd.1 g.toAdd.2
  rw [he]
  exact H.mul_mem (H.pow_mem (h _) _) (H.pow_mem (h _) _)

theorem eight_wild_test : freeRows Eight (fun _ : Bool => 3) {false} := by
  apply large_valuation eightPair eight_generated
  intro i hi
  rw [Set.mem_singleton_iff] at hi
  rw [hi]
  decide +kernel

theorem eight_high_test : freeRows Eight (fun _ : Bool => 5) Set.univ := by
  apply large_valuation eightPair eight_generated
  intro i _
  cases i <;> decide +kernel

theorem eight_low_block : ¬ freeRows Eight (fun _ : Bool => 3) Set.univ := by
  rintro ⟨x,y,hx,h⟩
  have he (i : Bool) : x i ^ 2 = 1 :=
    tame_abelian (MonoidHom.id Eight) (q := 2) (h i (Set.mem_univ _))
  have hg : eightPair true ∈ Subgroup.closure (Set.range x) := by rw [hx]; exact Subgroup.mem_top _
  have ht : (eightPair true)^2 = 1 := by
    generalize eightPair true = g at hg ⊢
    induction hg using Subgroup.closure_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact he i
    | one => exact one_pow _
    | mul a b _ _ ha hb => rw [mul_pow,ha,hb,one_mul]
    | inv a _ ha => rw [inv_pow,ha,inv_one]
  exact (by decide +kernel : (eightPair true)^2 ≠ 1) ht

end BostonMarkinMinimalRamificationLifting

end
