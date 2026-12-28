module

public import SingmasterPascalAndErdosMoserSystems.SpmInterfaces
public import SingmasterPascalAndErdosMoserSystems.SpmBinMirror

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

noncomputable def edgeFiber (e : ℝ) (t : ℕ) : Finset (ℕ × ℕ) :=
  (leftFiber t).filter fun x =>
    (x.2 : ℝ) < Real.exp ((Real.log x.1) ^ ((2 : ℝ)/3 + e))

theorem reduce_to_edge (h : MRSTTBulkBound) {e : ℝ} (he : 0 < e) (hu : e < 1) :
    ∃ T, ∀ t ≥ T, 1 < t → N t ≤ 2 * (edgeFiber e t).card + 4 := by
  obtain ⟨T,hT⟩ := h e he hu
  refine ⟨T, fun t ht ht' => ?_⟩
  have p : leftFiber t \ edgeFiber e t ⊆ leftFiber t := Finset.sdiff_subset
  have hbulk : (leftFiber t \ edgeFiber e t).card ≤ 2 := by
    apply hT t ht ht'
    intro x hx
    have a := p hx
    obtain ⟨eq,b⟩ := (mem_leftFiber ht').mp a
    exact ⟨eq,b, le_of_not_gt (fun lt => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨a,lt⟩))⟩
  have cut : edgeFiber e t ⊆ leftFiber t := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset cut] at hbulk
  have := N_le_twice_left ht'
  omega

theorem uniform_of_edge (h : MRSTTBulkBound) {e : ℝ} (he : 0 < e) (hu : e < 1)
    {B M : ℕ} (hb : ∀ t ≥ M, (edgeFiber e t).card ≤ B) :
    ∃ K : ℕ, ∀ t : ℕ, 1 < t → N t ≤ K := by
  obtain ⟨T,a⟩ := reduce_to_edge h he hu
  refine ⟨max (2*B+4) ((Finset.range (max M T)).sup N), fun t ht => ?_⟩
  by_cases b : t < max M T
  · exact le_max_of_le_right (Finset.le_sup (f := N) (Finset.mem_range.mpr b))
  · exact le_max_of_le_left ((a t (by omega) ht).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hb t (by omega))) 4))

end Spm
