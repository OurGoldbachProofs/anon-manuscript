import AlgebraicLifting.GTheorem.Necessity
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Group.PiLex

/-! Standard vectors for an ordered finite generating family. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.Macaulay

open Finset Module
open scoped Classical


variable {U V W K : Type} [Field K] [AddCommGroup V] [Module K V] [LinearOrder W]

def preceding (v : U → V) (e : U → W) (u : U) : Set V :=
  v '' {z | e z < e u}

def standard (K : Type) [Field K] [Module K V] (v : U → V) (e : U → W) (u : U) :=
  v u ∉ Submodule.span K (preceding v e u)

variable (K) [Fintype U] (v : U → V) (e : U → W)

def select (u : {z // standard K v e z}) : V := v u.val

theorem select_span : Submodule.span K (Set.range (select K v e)) =
    Submodule.span K (Set.range v) := by
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨u,rfl⟩; exact ⟨u.val,rfl⟩)
  let D := Submodule.span K (Set.range (select K v e))
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  change v u ∈ D
  by_contra hn
  obtain ⟨t,ht,he⟩ := exists_min_image (univ.filter (fun z => v z ∉ D)) e
    ⟨u,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have hz := (mem_filter.mp ht).2
  have hs : standard K v e t := by
    intro h
    have hl : Submodule.span K (preceding v e t) ≤ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz',rfl⟩
      by_contra hzn
      exact (show e z < e t from hz').not_ge (he z (mem_filter.mpr ⟨mem_univ _,hzn⟩))
    exact hz (hl h)
  exact hz (Submodule.subset_span ⟨⟨t,hs⟩,rfl⟩)

theorem select_independent (he : Function.Injective e) :
    LinearIndependent K (select K v e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc z
  by_contra hn
  obtain ⟨t,ht,hm⟩ := exists_max_image (univ.filter (fun u => c u ≠ 0))
    (fun u => e u.val) ⟨z,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  let D := Submodule.span K (preceding v e t.val)
  have hs : (∑ u ∈ univ.erase t, c u • select K v e u) ∈ D := by
    refine Submodule.sum_mem _ fun u hu => ?_
    by_cases ha : c u = 0
    · rw [ha,zero_smul]; exact D.zero_mem
    have hlt : e u.val < e t.val := lt_of_le_of_ne (hm u (mem_filter.mpr ⟨mem_univ _,ha⟩))
      (fun h => (mem_erase.mp hu).1 (Subtype.ext (he h)))
    exact D.smul_mem _ (Submodule.subset_span ⟨u.val,hlt,rfl⟩)
  rw [← add_sum_erase _ _ (mem_univ t)] at hc
  apply t.property
  apply (D.smul_mem_iff (mem_filter.mp ht).2).mp
  change c t • select K v e t ∈ D
  rw [eq_neg_of_add_eq_zero_left hc]
  exact D.neg_mem hs

theorem standard_count (he : Function.Injective e)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    Fintype.card {u // standard K v e u} = finrank K V := by
  rw [← finrank_span_eq_card (select_independent K v e he),select_span,hv,finrank_top]

variable {σ : Type} [Fintype σ]

abbrev ExpOrder (σ : Type) [Fintype σ] := Lex (Fin (Fintype.card σ) → ℕ)

def key (m : Multiset σ) : ExpOrder σ :=
  toLex fun i => m.count ((Fintype.equivFin σ).symm i)

theorem key_injective : Function.Injective (key (σ := σ)) := by
  intro m n h
  apply Multiset.ext.mpr
  intro a
  have he := congrFun (toLex.injective h) (Fintype.equivFin σ a)
  simpa only [Equiv.symm_apply_apply] using he

theorem key_add (m n : Multiset σ) : key (m + n) = key m + key n := by
  unfold key
  rw [← toLex_add]
  exact congrArg toLex (funext fun i => Multiset.count_add _ _ _)

def exponent {k : ℕ} (m : Sym σ k) : ExpOrder σ := key m.toMultiset

theorem exponent_injective (k : ℕ) : Function.Injective (exponent (σ := σ) (k := k)) :=
  key_injective.comp Sym.coe_injective

end AlgebraicLifting.GTheorem.Macaulay
