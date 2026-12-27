import Mathlib
import EffectivePCFAndArborealGalois.InverseTree
import EffectivePCFAndArborealGalois.SmallImages
import EffectivePCFAndArborealGalois.ArithmeticApplication
import EffectivePCFAndArborealGalois.StollCongruences
import EffectivePCFAndArborealGalois.SylvesterOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.AbsoluteImages

export EffectivePCFAndArborealGalois.InverseTree (representation tree truncate surjectivity finite_index)
export EffectivePCFAndArborealGalois.BinaryPortraits (W wreath)
export EffectivePCFAndArborealGalois.PreimageAction (action)
export EffectivePCFAndArborealGalois.ArithmeticApplication (uniform_index cost)

def glue (i : ℤˣ) (s : ℤˣ → tree) : tree :=
  ⟨fun
    | 0 => 1
    | n+1 => (wreath n).symm ⟨i, fun j => (s j).val n⟩,
   by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      apply (wreath n).injective
      refine EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext rfl ?_
      exact funext fun j => (s j).property n⟩

theorem project (n : ℕ) (w : W n) : ∃ t : tree, t.val n = w := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim (α := Unit) _ _⟩
  | succ n ih =>
    choose s hs using ih
    refine ⟨glue (wreath n w).flip (fun i => s ((wreath n w).part i)), ?_⟩
    apply (wreath n).injective
    refine EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext rfl ?_
    exact funext fun i => hs _

theorem infinite_from_levels (m k a : ℚ)
    (h : ∀ r, 2^r ≤ (action m k a (2*r+3)).range.index) :
    Infinite (tree ⧸ (representation m k a).range) := by
  classical
  refine ⟨fun hf => ?_⟩
  let Q := tree ⧸ (representation m k a).range
  let r := Nat.card Q
  let n := 2*r+3
  let F (q : Q) : W n ⧸ (action m k a n).range :=
    QuotientGroup.mk (q.out.val n)
  have sur : Function.Surjective F := by
    intro y
    obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨t,ht⟩ := project n w
    let q : Q := QuotientGroup.mk t
    refine ⟨q, ?_⟩
    have he : (q.out)⁻¹ * t ∈ (representation m k a).range :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    obtain ⟨g,hg⟩ := he
    apply QuotientGroup.eq.mpr
    rw [← ht]
    exact ⟨g, congrArg (fun u : tree => u.val n) hg⟩
  have hc := Nat.card_le_card_of_surjective F sur
  rw [← Subgroup.index_eq_card] at hc
  exact (Nat.not_le_of_gt (Nat.lt_two_pow_self (n := r))) ((h r).trans hc)

theorem walls :
    Infinite (tree ⧸ (representation 0 (-2) 0).range) ∧
    Infinite (tree ⧸ (representation 0 (-1) 0).range) ∧
    Infinite (tree ⧸ (representation 0 0 0).range) :=
  ⟨infinite_from_levels _ _ _ (fun r => (SmallImages.unbounded_indices r).1),
   infinite_from_levels _ _ _ (fun r => (SmallImages.unbounded_indices r).2.1),
   infinite_from_levels _ _ _ (fun r => (SmallImages.unbounded_indices r).2.2)⟩

theorem all_automorphisms :
    Function.Surjective (representation 0 1 0) ∧
    Function.Surjective (representation 0 2 0) ∧
    Function.Surjective (representation (1/2) (3/4) 0) :=
  ⟨surjectivity StollCongruences.plus_one, surjectivity StollCongruences.plus_two,
    surjectivity SylvesterOrbit.odoni⟩

theorem effective (abc : ArborealInterfaces.EffectiveABC) {c : ℤ}
    (h : ¬CriticalDenominators.PCF 2 c) {N : ℕ}
    (layers : ∀ n ≥ N, IndexCertificate.Layer c n) :
    Finite (tree ⧸ (representation 0 c 0).range) ∧
    (representation 0 c 0).range.index ≤ 2^cost N :=
  finite_index (IndexCertificate.tree_regular h) (uniform_index abc h layers)

end EffectivePCFAndArborealGalois.AbsoluteImages

#print axioms EffectivePCFAndArborealGalois.AbsoluteImages.project
#print axioms EffectivePCFAndArborealGalois.AbsoluteImages.infinite_from_levels
#print axioms EffectivePCFAndArborealGalois.AbsoluteImages.walls
#print axioms EffectivePCFAndArborealGalois.AbsoluteImages.all_automorphisms
#print axioms EffectivePCFAndArborealGalois.AbsoluteImages.effective
