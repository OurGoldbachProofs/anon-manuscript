import AlgebraicLifting.MixedVolume.VolumeTorus
import AlgebraicLifting.MixedVolume.BlockSimplex
import AlgebraicLifting.MixedVolume.BlockDegrees
import AlgebraicLifting.Core.F64Torus

/-! # The cubic power map in the field of order 64

After shifting modulo 63, both rows fit in six times the standard
simplex, including the modified row. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open AlgebraicLifting.Core AlgebraicLifting.Core.F64
open Finset
open scoped Pointwise Classical

theorem field64_translate_spectrum (changed : Bool) :
    TorusEstimate (fun x : Solutions changed => x.val) cubic 36 := by
  let τ := fun _ : Fin 2 => ()
  let d := fun _ : Unit => 6
  obtain ⟨V, h0, he⟩ := blockPoly_hull τ d
  let P : Poly (Fin 2) := ⟨V, 0, h0⟩
  have hV : mixedVolume (fun _ => P.body) = 36 := by
    have hv := mixedVolume_dilated_simplex (fun _ : Fin 2 => 6)
    simp_rw [simplex_dilate] at hv
    change mixedVolume (fun _ => hull V) = 36
    rw [← he, hv]
    norm_num
  have hm (e : Fin 2 →₀ ℕ) (h : Finsupp.weight (fun _ => 1 : Fin 2 → ℕ) e ≤ 6) :
      embed e ∈ P.body := by
    change embed e ∈ hull V
    rw [← he, mem_blockPoly_iff]
    rintro ⟨⟩
    rw [← blockWeight_sum]
    exact h
  rw [← hV]
  refine modularTorusBKK (fun _ => P) leading exponent (fun _ => 1)
    (fun i u => tailValue u + correction changed i u) (fun _ => one_ne_zero)
    cubic (fun _ _ => 0) (fun i => Finsupp.single i 3) folded ?_ ?_ leading_det tail_even
    (fun i => hm _ (by simp [Finsupp.weight_single])) (fun i u _ => hm _ (tail_weight i u))
    _ Subtype.val_injective (solution_character changed)
  · intro i k
    simp [cubic, leading, Finsupp.single_apply, eq_comm, Nat.ModEq]
  · intro i u k
    simp [cubic, ite_mul, folded, F64.card, Nat.ModEq]

end AlgebraicLifting.MixedVolume
