module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def edge (m d : ℕ) := (path m d:ℝ) / (3/2:ℝ)^d

noncomputable def cap (m d : ℕ) := ((path m d:ℝ) + 1/2) / (3/2:ℝ)^d

def prefixOK (x : ℝ) (d : ℕ) : Prop := ∀ i ≤ d, frac 3 2 x i < 1/2

theorem edge_mono (m : ℕ) : Monotone (edge m) := by
  apply monotone_nat_of_le_succ
  intro n
  have hn : 3*path m n ≤ 2*path m (n+1) := by rw [path,jump_spec]; omega
  have hh : 3*(path m n:ℝ) ≤ 2*(path m (n+1):ℝ) := by exact_mod_cast hn
  unfold edge
  rw [pow_succ]
  field_simp
  linarith

theorem prefix_path {x : ℝ} {d : ℕ} (hx : 0 ≤ x) (h : prefixOK x d)
    (i : ℕ) (hi : i ≤ d) : whole 3 2 x i = path ⌊x⌋₊ i := by
  induction i with
  | zero => simp [whole,orbit,path]
  | succ i ih =>
    rw [forced_jump hx (h i (by omega)) (h _ hi), ih (by omega), path]

theorem cylinder {x : ℝ} {m i : ℕ} (hx : 0 ≤ x) :
    (edge m i ≤ x ∧ x < cap m i) ↔
      whole 3 2 x i = path m i ∧ frac 3 2 x i < 1/2 := by
  unfold edge cap
  rw [div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  have he : (whole 3 2 x i:ℝ) + frac 3 2 x i = x * (3/2:ℝ)^i := by
    simpa only [orbit,Nat.cast_ofNat] using decomposition (p := 3) (q := 2) (n := i) hx
  constructor
  · intro h
    have hw : whole 3 2 x i = path m i := by
      apply (Nat.floor_eq_iff (by unfold orbit; positivity)).mpr
      simp only [orbit,Nat.cast_ofNat]
      exact ⟨h.1,by linarith [h.2]⟩
    rw [hw] at he
    exact ⟨hw,by linarith [h.2]⟩
  · rintro ⟨hw,hf⟩
    rw [hw] at he
    have h0 : 0 ≤ frac 3 2 x i := Int.fract_nonneg _
    constructor <;> linarith

theorem exact_prefix {x : ℝ} {m d : ℕ} (hx : 0 ≤ x) :
    (⌊x⌋₊ = m ∧ prefixOK x d) ↔ edge m d ≤ x ∧ ∀ i ≤ d, x < cap m i := by
  constructor
  · rintro ⟨rfl,h⟩
    have he (i : ℕ) (hi : i ≤ d) :=
      (cylinder (m := ⌊x⌋₊) (i := i) hx).mpr ⟨prefix_path hx h i hi,h i hi⟩
    exact ⟨(he d le_rfl).1, fun i hi => (he i hi).2⟩
  · rintro ⟨he,h⟩
    have hh (i : ℕ) (hi : i ≤ d) :=
      (cylinder (m := m) (i := i) hx).mp ⟨(edge_mono m hi).trans he,h i hi⟩
    exact ⟨by simpa [whole,orbit,path] using (hh 0 (by omega)).1, fun i hi => (hh i hi).2⟩

end Iwm
