module

public import EffectiveMordellLangAndChabauty.PadicDisk
public import EffectiveMordellLangAndChabauty.PadicDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open scoped Classical

variable {p g r w : ℕ} [Fact p.Prime] {X Y : Type*} [Fintype Y]

/-- The differential is allowed to depend on the residue disk.
Index all choices by nonzero elements of the annihilator. -/
abbrev LogVector (A : LogConditions p g r w) := {v : A.equations.ker // v ≠ 0}

/-- Geometric data for a rational point type X reducing to Y.
No finiteness of X and no point-count inequality are assumed.
The parameter is the uniformizer divided by p. -/
structure ChabautyCharts (p g r w : ℕ) [Fact p.Prime] (X Y : Type*) [Fintype Y] where
  logs : LogConditions p g r w
  reduction : X → Y
  parameter : X → ℚ_[p]
  inside : ∀ x, ‖parameter x‖ ≤ 1
  separate : ∀ x z, reduction x = reduction z → parameter x = parameter z → x = z
  form : Y → LogVector logs → PowerSeries ℤ_[p]
  constant : Y → LogVector logs → ℚ_[p]
  order : Y → LogVector logs → ℕ
  reduced : ∀ y v, DiskOrder (form y v) (order y v)
  vanishes : ∀ y v x, reduction x = y → diskIntegral (form y v) (constant y v) (parameter x) = 0
  series : 0 < w → ∀ m : Y → ℕ, (∀ y v, m y ≤ order y v) → CanonicalSeries g (∑ y, m y) w

def baseOrder (C : ChabautyCharts p g r w X Y) (y : Y) : ℕ :=
  sInf (Set.range (C.order y))

theorem logVector_exists (A : LogConditions p g r w) (hr : r < g) :
    Nonempty (LogVector A) := by
  have hg := annihilatorDimension A
  have hw : 0 < Module.finrank ℚ_[p] A.equations.ker := by rw [A.reduction]; omega
  have := Module.nontrivial_of_finrank_pos hw
  obtain ⟨v, hv⟩ := exists_ne (0 : A.equations.ker)
  exact ⟨⟨v, hv⟩⟩

theorem baseOrder_attained (C : ChabautyCharts p g r w X Y) (hr : r < g) (y : Y) :
    ∃ v, C.order y v = baseOrder C y := by
  have := logVector_exists C.logs hr
  exact Nat.sInf_mem (Set.range_nonempty (C.order y))

theorem baseDegree (C : ChabautyCharts p g r w X Y) (hr : r < g) :
    ∑ y, baseOrder C y ≤ 2 * r := by
  have hg := annihilatorDimension C.logs
  apply stollDegree C.logs hr
  exact C.series (by omega) (baseOrder C) fun y v ↦ Nat.sInf_le ⟨v, rfl⟩

theorem chartFiber (C : ChabautyCharts p g r w X Y) (hr : r < g)
    (S : Finset X) (y : Y) :
    (S.filter fun x ↦ C.reduction x = y).card ≤
      1 + baseOrder C y + diskDelta p (baseOrder C y) := by
  obtain ⟨v, hv⟩ := baseOrder_attained C hr y
  let T := S.filter fun x ↦ C.reduction x = y
  have hred : ∀ x ∈ T, C.reduction x = y := fun _ h ↦ (Finset.mem_filter.mp h).2
  have hi : Set.InjOn C.parameter (T : Set X) := by
    intro x hx z hz he
    exact C.separate x z ((hred x hx).trans (hred z hz).symm) he
  rw [← Finset.card_image_iff.mpr hi, ← hv]
  apply diskBound (c := C.constant y v) (C.reduced y v)
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨C.inside x, C.vanishes y v x (hred x hx)⟩

theorem chartSum (C : ChabautyCharts p g r w X Y) (hr : r < g) (S : Finset X) :
    S.card ≤ Fintype.card Y + (∑ y, baseOrder C y) +
      ∑ y, diskDelta p (baseOrder C y) := by
  have hm : Set.MapsTo C.reduction (S : Set X) (Finset.univ : Finset Y) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ ↦ chartFiber C hr S y)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    using hs

theorem finiteChartCount {N : ℕ} (h : ∀ S : Finset X, S.card ≤ N) :
    Finite X ∧ Nat.card X ≤ N := by
  rcases finite_or_infinite X with hfin | hinf
  · let _ := Fintype.ofFinite X
    exact ⟨hfin, by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using h Finset.univ⟩
  · obtain ⟨S, hs⟩ := Infinite.exists_subset_card_eq X (N + 1)
    have := h S
    omega

/-- The sum of the actual local errors, valid for every prime. -/
theorem chabautyExact (C : ChabautyCharts p g r w X Y) (hr : r < g) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + (∑ y, baseOrder C y) +
      ∑ y, diskDelta p (baseOrder C y) :=
  finiteChartCount (chartSum C hr)

theorem deltaSum_mul (p : ℕ) (m : Y → ℕ) :
    (p - 2) * (∑ y, diskDelta p (m y)) ≤ ∑ y, m y := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ diskDelta_mul_le

/-- The floor applies after summation over all residue disks. -/
theorem chabautyStoll (C : ChabautyCharts p g r w X Y) (hr : r < g) (hp : 2 < p) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + 2 * r + 2 * r / (p - 2) := by
  have hb := baseDegree C hr
  have hd := (deltaSum_mul p (baseOrder C)).trans hb
  rw [Nat.mul_comm] at hd
  have hδ := (Nat.le_div_iff_mul_le (show 0 < p - 2 by omega)).mpr hd
  obtain ⟨hfin, hcount⟩ := chabautyExact C hr
  exact ⟨hfin, hcount.trans (Nat.add_le_add (Nat.add_le_add_left hb _) hδ)⟩

theorem chabautyLargePrime (C : ChabautyCharts p g r w X Y)
    (hr : r < g) (hp : 2 * r + 2 < p) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + 2 * r := by
  have h := chabautyStoll C hr (by omega)
  rw [Nat.div_eq_of_lt (show 2 * r < p - 2 by omega), Nat.add_zero] at h
  exact h

theorem colemanBound (C : ChabautyCharts p g r w X Y)
    (hr : r < g) (hp : 2 * g < p) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + (2 * g - 2) := by
  obtain ⟨hfin, hc⟩ := chabautyLargePrime C hr (by omega)
  exact ⟨hfin, hc.trans (Nat.add_le_add_left (by omega) _)⟩

variable {L E : ℂ → ℂ}

theorem analyticChabauty (C : ChabautyCharts p g r w X Y)
    (B : StrongBSD r L E) (h : analyticOrderAt L 1 < g) (hp : 2 < p) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + 2 * r + 2 * r / (p - 2) :=
  chabautyStoll C (rankBelowGenus B h) hp

theorem analyticColeman (C : ChabautyCharts p g r w X Y)
    (B : StrongBSD r L E) (h : analyticOrderAt L 1 < g) (hp : 2 * g < p) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + (2 * g - 2) :=
  colemanBound C (rankBelowGenus B h) hp

#print axioms logVector_exists
#print axioms baseOrder_attained
#print axioms baseDegree
#print axioms chartFiber
#print axioms chartSum
#print axioms finiteChartCount
#print axioms chabautyExact
#print axioms deltaSum_mul
#print axioms chabautyStoll
#print axioms chabautyLargePrime
#print axioms colemanBound
#print axioms analyticChabauty
#print axioms analyticColeman

end
end EffectiveMordellLangAndChabauty
