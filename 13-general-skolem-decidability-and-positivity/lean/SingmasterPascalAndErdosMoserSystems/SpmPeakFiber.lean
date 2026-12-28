module

public import SingmasterPascalAndErdosMoserSystems.SpmPeakOrder
public import SingmasterPascalAndErdosMoserSystems.SpmPeakEscape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

noncomputable def signedLevel (d i : ℕ) : ℝ :=
  (descPochhammer ℝ d).eval (peak d i) / d.factorial

theorem abs_signed (d i : ℕ) : |signedLevel d i| = level d i := by
  rw [signedLevel, abs_div, abs_of_pos (by positivity : 0 < (d.factorial : ℝ))]
  rfl

def radius (d i : ℕ) := min i (d-2-i)

theorem peak_radius {d i : ℕ} (hi : i < d-1) :
    heightAt d (peak d i) = heightAt d (peak d (radius d i)) := by
  unfold radius
  rcases le_total i (d-2-i) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact le_antisymm (peak_reflect_le (by omega)) (peak_reflect_le (by omega))

theorem level_fibre {d i j : ℕ} (hi : i < d-1) (hj : j < d-1)
    (e : level d i = level d j) : j = i ∨ j = d-2-i := by
  rw [level, level, div_left_inj₀ (by positivity), peak_radius hi, peak_radius hj] at e
  rcases lt_trichotomy (radius d i) (radius d j) with h|h|h
  · exact False.elim ((peak_decrease h (by unfold radius; omega)).ne e.symm)
  · unfold radius at h
    omega
  · exact False.elim ((peak_decrease h (by unfold radius; omega)).ne e)

noncomputable def criticalMatches (k l i : ℕ) : Finset ℕ :=
  (Finset.range (l-1)).filter fun j => signedLevel k i = signedLevel l j

noncomputable def common (k l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k-1), (criticalMatches k l i).card

theorem matches_le (k l i : ℕ) : (criticalMatches k l i).card ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty (criticalMatches k l i) with h|⟨j,h⟩
  · simp [h]
  obtain ⟨hj,e⟩ := Finset.mem_filter.mp h
  have sub : criticalMatches k l i ⊆ {j,l-2-j} := by
    intro m hm
    obtain ⟨hh,f⟩ := Finset.mem_filter.mp hm
    have g : level l j = level l m := by rw [← abs_signed, ← abs_signed, ← e, f]
    simpa using level_fibre (Finset.mem_range.mp hj) (Finset.mem_range.mp hh) g
  exact (Finset.card_le_card sub).trans (by
    exact (Finset.card_insert_le _ _).trans (by simp))

theorem common_le {k l : ℕ} (hk : 2 ≤ k) (hl : k < l) :
    common k l ≤ 2 * (k-2) := by
  obtain ⟨i,hi,h⟩ := peak_escape hk hl
  have a : criticalMatches k l i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨g,e⟩ := Finset.mem_filter.mp hj
    apply (h j (Finset.mem_range.mp g)).ne
    rw [← abs_signed, ← abs_signed, e]
  have b := Finset.mem_range.mpr hi
  rw [common, ← Finset.sum_erase_add _ _ b, a, Finset.card_empty, add_zero]
  refine (Finset.sum_le_sum fun j _ => matches_le k l j).trans ?_
  simp only [Finset.sum_const, Finset.card_erase_of_mem b, Finset.card_range,
    smul_eq_mul]
  omega

end Spm
