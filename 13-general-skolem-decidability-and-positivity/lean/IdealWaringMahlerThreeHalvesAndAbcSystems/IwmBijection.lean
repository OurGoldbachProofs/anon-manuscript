module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmCylinders
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def candidate (m : ℕ) := sSup (Set.range (edge m))

def admissible (m : ℕ) : Prop :=
  0 < m ∧ BddAbove (Set.range (edge m)) ∧ ∀ i, candidate m < cap m i

theorem recover {m : ℕ} (h : admissible m) :
    ZNumber (candidate m) ∧ ⌊candidate m⌋₊ = m := by
  have he (i : ℕ) : edge m i ≤ candidate m := le_csSup h.2.1 (Set.mem_range_self _)
  have hm := h.1
  have hp : 0 < candidate m := lt_of_lt_of_le (by simp [edge,path,hm]) (he 0)
  have hh (i : ℕ) := (cylinder hp.le).mp ⟨he i,h.2.2 i⟩
  exact ⟨⟨hp,fun i => (hh i).2⟩,by simpa [orbit,whole,path] using (hh 0).1⟩

theorem seed_admissible {x : ℝ} (h : ZNumber x) : admissible ⌊x⌋₊ := by
  have hb (i : ℕ) := (cylinder (m := ⌊x⌋₊) (i := i) h.1.le).mpr
    ⟨integer_trajectory h i,h.2 i⟩
  have hu : x ∈ upperBounds (Set.range (edge ⌊x⌋₊)) := by
    rintro _ ⟨i,rfl⟩
    exact (hb i).1
  exact ⟨positive_seed h,⟨x,hu⟩,fun i => (csSup_le (Set.range_nonempty _) hu).trans_lt (hb i).2⟩

noncomputable def mahlerEquiv : {x : ℝ // ZNumber x} ≃ {m : ℕ // admissible m} where
  toFun x := ⟨⌊x.val⌋₊,seed_admissible x.property⟩
  invFun m := ⟨candidate m.val,(recover m.property).1⟩
  left_inv x := Subtype.ext (z_unique (recover (seed_admissible x.property)).1
    x.property (recover (seed_admissible x.property)).2)
  right_inv m := Subtype.ext (recover m.property).2

end Iwm
