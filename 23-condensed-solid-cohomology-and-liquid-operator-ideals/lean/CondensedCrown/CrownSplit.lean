import CondensedCrown.CrownRate
import CondensedCrown.JointContract

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

open Budget
variable {q l k : ℕ} {ι : Type} [Fintype ι]

variable [Fact q.Prime] {U X Y : Type}
  [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
  [AddCommGroup X] [Module (ZMod q) X] [Fintype X]
  [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]

abbrev Family (q : ℕ) [Fact q.Prime] (Y : Type) [AddCommGroup Y] [Module (ZMod q) Y] :=
  (u : ℕ) → Fin ((q^s)^2) → Y →ₗ[ZMod q] (Fin u → ZMod q)

def mix (P : Family q Y) (w : ℕ → ℝ) (B : U →ₗ[ZMod q] X) (C : U →ₗ[ZMod q] Y) :=
  ∑ u ∈ Icc a c, w u * ((((q^s:ℕ):ℝ)^2)⁻¹ *
    ∑ j, full (B.prod ((P u j).comp C)))

def error (P : Family q Y) (w : ℕ → ℝ) (V : Submodule (ZMod q) U) (C : U →ₗ[ZMod q] Y) :=
  full (C.domRestrict V) - ∑ u ∈ Icc a c, w u * ((((q^s:ℕ):ℝ)^2)⁻¹ *
    ∑ j, full ((P u j).comp (C.domRestrict V)))

omit [Fintype X] [Fintype Y] in
lemma split_full (B : U →ₗ[ZMod q] X) (C : U →ₗ[ZMod q] Y) :
    full (B.prod C) = full (C.domRestrict B.ker) := by
  have he : Function.Injective (B.prod C) ↔ Function.Injective (C.domRestrict B.ker) := by
    constructor
    · intro h x y he
      apply Subtype.ext
      exact h (Prod.ext ((LinearMap.mem_ker.mp x.property).trans
        (LinearMap.mem_ker.mp y.property).symm) he)
    intro h
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hh : (B x, C x) = (0,0) := hx
    have hx' : x ∈ B.ker := LinearMap.mem_ker.mpr (congrArg Prod.fst hh)
    have ht : (⟨x,hx'⟩ : B.ker) = 0 := h ((show C x = 0 from congrArg Prod.snd hh).trans
      (map_zero (C.domRestrict B.ker)).symm)
    exact congrArg Subtype.val ht
  simp only [full,he]

def piece (P : Family q Y) (w : ℕ → ℝ) (k : ℕ) (V : Spaces q U k)
    (B : U →ₗ[ZMod q] X) (C : U →ₗ[ZMod q] Y) :=
  (if B.ker = V.val then (1:ℝ) else 0) * error P w V.val C

omit [Fintype X] [Fintype Y] in
lemma slice (P : Family q Y) (w : ℕ → ℝ) (B : U →ₗ[ZMod q] X) (C : U →ₗ[ZMod q] Y)
    (k : ℕ) :
    ∑ V : Spaces q U k, piece P w k V B C =
      if finrank (ZMod q) B.ker = k then error P w B.ker C else 0 := by
  split
  next h =>
    rw [sum_eq_single (⟨B.ker,h⟩ : Spaces q U k)]
    · simp [piece]
    · intro W _ hw
      have he : B.ker ≠ W.val := fun he => hw (Subtype.ext he.symm)
      simp [piece,he]
    simp
  next h =>
    refine sum_eq_zero fun W _ => ?_
    have he : B.ker ≠ W.val := fun he => h (he.symm ▸ W.property)
    simp [piece,he]

omit [Fintype X] [Fintype Y] in
theorem exact_split (hl : finrank (ZMod q) U = l) (P : Family q Y)
    (w : ℕ → ℝ) (B : U →ₗ[ZMod q] X) (C : U →ₗ[ZMod q] Y) :
    full (B.prod C) = mix P w B C +
      ∑ k ∈ range (l+1), ∑ V : Spaces q U k, piece P w k V B C := by
  have hh := B.finrank_range_add_finrank_ker
  simp_rw [slice]
  rw [sum_eq_single (finrank (ZMod q) B.ker)]
  · rw [ite_eq_left rfl,split_full,mix,error]
    simp_rw [split_full]
    exact (add_sub_cancel _ _).symm
  · intro i _ hi
    simp [Ne.symm hi]
  exact fun h => False.elim (h (mem_range.mpr (by omega)))

end CondensedCrown.Crown
