import AlgebraicLifting.GTheorem.RealKernel
import AlgebraicLifting.GTheorem.RealUnit

/-! Strong Lefschetz on the real support rows in degrees zero and one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.RealStar
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {n : ℕ} {s : Finset (Fin (n+2) → ℝ)} {o : Fin (n+2) → ℝ} {B : TopFan s o}
  {q : U (n+2)} {I J : Finset (Idx (n+2))} {j k : Idx (n+2)}
  {w z : Row s → ℝ} (p : ChamberPolar B.D)

theorem free_slot (hc : J.card < n+2) :
    ∃ k ∉ J, k ≠ 0 := by
  have h : ¬ Star.slots (n+2) ⊆ J := fun he =>
    hc.not_ge ((slots_card _).symm.trans_le (card_le_card he))
  obtain ⟨k,hk,hn⟩ := not_subset.mp h
  exact ⟨k,hn,(slots_mem _).mp hk⟩

theorem hard_lefschetz_one (c : Context s o) (g : Direction B q)
    (h : I ⊆ J) (hJ : J ⊆ Star.slots (n+2)) (hi : I.card = 1) (hc : J.card < n+2) :
    Injective (multiply p g h hJ) := by
  obtain ⟨j,rfl⟩ := card_eq_one.mp hi
  obtain ⟨k,hk,hk'⟩ := free_slot hc
  have hj := h (mem_singleton_self _)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨w,hw⟩ := image_singleton p j q x.property
  have he : evaluate B hJ x.val = 0 := congrArg Subtype.val hx
  rw [← hw,image_eval p h hJ] at he
  exact Subtype.ext (hw.symm.trans
    (kernel_row p c ((slots_mem _).mp (hJ hj)) (detect p hJ hj hk hk' he)))

theorem hard_lefschetz_low (c : Context s o) (g : Direction B q)
    (h : I ⊆ J) (hJ : J ⊆ Star.slots (n+2))
    (hi : I.card ≤ 1) (hc : I.card + J.card ≤ n+2) : Injective (multiply p g h hJ) := by
  by_cases hz : I.card = 0
  · exact hard_lefschetz_zero p g h hJ hz
  exact hard_lefschetz_one p c g h hJ (by omega) (by omega)

end AlgebraicLifting.GTheorem.RealStar
