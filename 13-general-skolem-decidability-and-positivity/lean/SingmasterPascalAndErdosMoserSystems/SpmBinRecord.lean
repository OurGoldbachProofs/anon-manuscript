module

public import SingmasterPascalAndErdosMoserSystems.SpmBinRecordValues
public import SingmasterPascalAndErdosMoserSystems.SpmBinMirror

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- The six columns below the cutoff are settled by two gaps and
uniqueness in the other columns, including the trivial first column. -/
theorem record_left : leftFiber 3003 = {(3003,1), (78,2), (15,5), (14,6)} := by
  ext ⟨n,k⟩
  rw [mem_leftFiber (by decide)]
  constructor
  · rintro ⟨h,l⟩
    have hk := record_cutoff l h
    have hp : 0 < k := (entry_bounds (show 1 < n.choose k by omega)).1
    interval_cases k
    · rw [Nat.choose_one_right] at h
      simp [h]
    · have := row_unique (by decide) (by omega) (by decide) (h.trans record_triangle.symm)
      simp [this]
    · exact False.elim (record_cubic h)
    · exact False.elim (record_quartic h)
    · have := row_unique (by decide) (by omega) (by decide) (h.trans record_quintic.symm)
      simp [this]
    · have := row_unique (by decide) (by omega) (by decide) (h.trans record_sextic.symm)
      simp [this]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨Nat.choose_one_right _, by decide⟩
    · exact ⟨record_triangle, by decide⟩
    · exact ⟨record_quintic, by decide⟩
    · exact ⟨record_sextic, by decide⟩

theorem record_fiber : fiber 3003 =
    {(3003,1), (78,2), (15,5), (14,6), (3003,3002), (78,76), (15,10), (14,8)} := by
  rw [← fiber_split (by decide : 1 < 3003), record_left]
  decide

theorem record_multiplicity : N 3003 = 8 := by
  rw [N, record_fiber]
  decide

end Spm
