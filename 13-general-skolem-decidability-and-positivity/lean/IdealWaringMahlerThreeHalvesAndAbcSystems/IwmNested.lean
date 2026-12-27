module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmEscape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def chain (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 3
  | n+1 => (diagonal_step (chain f n) (3*f n*(81/16)^n)).choose

theorem chain_step (f : ℕ → ℝ) (n : ℕ) :
    Step (chain f n) (chain f (n+1)) (3*f n*(81/16)^n) := by
  rw [chain]
  exact (diagonal_step _ _).choose_spec

theorem nested (f : ℕ → ℝ) (i j : ℕ) (h : i ≤ j) (x : ℝ)
    (hx : Cell (chain f j) (x * (81/16)^j)) : Cell (chain f i) (x * (81/16)^i) := by
  induction j,h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih =>
    rw [pow_succ,mul_comm _ (81/16:ℝ),mul_left_comm] at hx
    exact ih ((chain_step f j _ hx).1)

noncomputable def start (f : ℕ → ℝ) (n : ℕ) := chain f n / (81/16)^n

theorem start_mem (f : ℕ → ℝ) (n : ℕ) : Cell (chain f n) (start f n * (81/16)^n) := by
  unfold start Cell
  rw [div_mul_cancel₀ _ (by positivity)]
  exact ⟨le_rfl,by linarith⟩

theorem common_point (f : ℕ → ℝ) : ∃ y : ℝ, ∀ i : ℕ, Cell (chain f i) (y * (81/16)^i) := by
  have h (i j : ℕ) : start f j ≤ (chain f i + 1/5) / (81/16)^i := by
    rcases le_total i j with h|h
    · exact (le_div_iff₀ (by positivity)).mpr (nested f i j h _ (start_mem f j)).2
    · have hl : start f j ≤ start f i :=
        (div_le_iff₀ (by positivity)).mpr (nested f j i h _ (start_mem f i)).1
      exact hl.trans ((le_div_iff₀ (by positivity)).mpr (start_mem f i).2)
  have hb (i : ℕ) : (chain f i + 1/5) / (81/16)^i ∈ upperBounds (Set.range (start f)) := by
    rintro _ ⟨j,rfl⟩
    exact h i j
  refine ⟨sSup (Set.range (start f)),fun i => ⟨?_,?_⟩⟩
  · exact (div_le_iff₀ (by positivity)).mp (le_csSup ⟨_,hb i⟩ (Set.mem_range_self i))
  · exact (le_div_iff₀ (by positivity)).mp (csSup_le (Set.range_nonempty _) (hb i))

end Iwm
