import KneserPoulsenHigherLiftSystems.KphTransport
import KneserPoulsenHigherLiftSystems.KphShell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Splice

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [T2Space E]
  [BorelSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
  {A B C D K L : Set E}

/-- Two union comparisons can share a pivot of invariant volume.
The cross-block condition is needed only at the source. -/
theorem unions (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (hd : IsCompact D) (hk : IsCompact K) (hv : μ.real K = μ.real L)
    (hp : A ∩ B ⊆ K) (hq : L ⊆ C ∩ D)
    (hu : μ.real C ≤ μ.real A) (hw : μ.real D ≤ μ.real B) :
    μ.real (C ∪ D) ≤ μ.real (A ∪ B) := by
  have he := MeasureTheory.measureReal_union_add_inter (μ := μ)
    hb.measurableSet ha.measure_lt_top.ne hb.measure_lt_top.ne
  have hf := MeasureTheory.measureReal_union_add_inter (μ := μ)
    hd.measurableSet hc.measure_lt_top.ne hd.measure_lt_top.ne
  have h₁ := MeasureTheory.measureReal_mono hp (μ := μ) hk.measure_lt_top.ne
  have h₂ := MeasureTheory.measureReal_mono hq (μ := μ) (hc.inter hd).measure_lt_top.ne
  linarith only [he,hf,h₁,h₂,hv,hu,hw]

theorem intersections (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (hd : IsCompact D) (hl : IsCompact L) (hv : μ.real K = μ.real L)
    (hp : K ⊆ A ∪ B) (hq : C ∪ D ⊆ L)
    (hu : μ.real A ≤ μ.real C) (hw : μ.real B ≤ μ.real D) :
    μ.real (A ∩ B) ≤ μ.real (C ∩ D) := by
  have he := MeasureTheory.measureReal_union_add_inter (μ := μ)
    hb.measurableSet ha.measure_lt_top.ne hb.measure_lt_top.ne
  have hf := MeasureTheory.measureReal_union_add_inter (μ := μ)
    hd.measurableSet hc.measure_lt_top.ne hd.measure_lt_top.ne
  have h₁ := MeasureTheory.measureReal_mono hp (μ := μ) (ha.union hb).measure_lt_top.ne
  have h₂ := MeasureTheory.measureReal_mono hq (μ := μ) hl.measure_lt_top.ne
  linarith only [he,hf,h₁,h₂,hv,hu,hw]

omit [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [BorelSpace E] in
theorem cross {ι κ : Type*} (P : ι → Set E) (Q : κ → Set E)
    (hu : ∀ i j, P i ∩ Q j ⊆ K) (hi : ∀ i j, K ⊆ P i ∪ Q j) :
    (⋃ i, P i) ∩ (⋃ j, Q j) ⊆ K ∧ K ⊆ (⋂ i, P i) ∪ (⋂ j, Q j) := by
  classical
  constructor
  · rintro x ⟨hx,hy⟩
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,k⟩ := Set.mem_iUnion.mp hy
    exact hu i j ⟨h,k⟩
  intro x hx
  by_cases hp : x ∈ ⋂ i, P i
  · exact Or.inl hp
  rw [Set.mem_iInter,not_forall] at hp
  obtain ⟨i,h⟩ := hp
  exact Or.inr (Set.mem_iInter.mpr fun j => (hi i j hx).resolve_left h)

end Splice

namespace PowerPencil

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def site (p q : E) (t : ℝ) := (1-t) • p + t • q
def mark (p q : E) (u v t : ℝ) := (1-t)*u + t*v - t*(1-t)*‖p-q‖^2
def part (p : E) (w : ℝ) := {x | power p w x ≤ 0}

theorem exact_power (p q x : E) (u v t : ℝ) :
    power (site p q t) (mark p q u v t) x = (1-t)*power p u x + t*power q v x := by
  unfold power site mark
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- The pivotal ball works simultaneously at every common squared-radius level. -/
theorem bridge (p q : E) (u v s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let C := part (site p q t) (mark p q u v t+s)
    part p (u+s) ∩ part q (v+s) ⊆ C ∧ C ⊆ part p (u+s) ∪ part q (v+s) := by
  dsimp only
  rw [show mark p q u v t+s = mark p q (u+s) (v+s) t by unfold mark; ring]
  have hl := sub_nonneg.mpr ht.2
  constructor
  · rintro x ⟨hx,hy⟩
    change power _ _ x ≤ 0
    rw [exact_power]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hl hx)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hy)
  intro x hx
  change power _ _ x ≤ 0 at hx
  rw [exact_power] at hx
  change power p _ x ≤ 0 ∨ power q _ x ≤ 0
  by_contra! hn
  have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (power p (u+s) x) (power q (v+s) x)) hl)
    (mul_le_mul_of_nonneg_left (min_le_right (power p (u+s) x) (power q (v+s) x)) ht.1)
  linarith only [hx,h,lt_min hn.1 hn.2]

end PowerPencil

end KneserPoulsenHigherLiftSystems
