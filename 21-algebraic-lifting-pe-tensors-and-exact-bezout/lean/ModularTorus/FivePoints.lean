import ModularTorus.Sparse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ModularTorus.FivePoints
open Finset
open scoped Fin.CommRing

/-- Exponents in the three factors of the multiplicative torus over the
field of four elements, after choosing an element of order three. -/
abbrev Cube := Multiplicative (Fin 3 × Fin 3 × Fin 3)
abbrev Axis := Multiplicative (Fin 3)

def points : Fin 5 → Cube :=
  ![Multiplicative.ofAdd (0,0,0), Multiplicative.ofAdd (1,0,0),
    Multiplicative.ofAdd (0,1,0), Multiplicative.ofAdd (0,0,1),
    Multiplicative.ofAdd (2,2,2)]

def dot (a b : Fin 3 × Fin 3 × Fin 3) : Fin 3 :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def project (v : Cube) : Cube →* Axis where
  toFun x := Multiplicative.ofAdd (dot v.toAdd x.toAdd)
  map_one' := by
    change Multiplicative.ofAdd (dot v.toAdd 0) = Multiplicative.ofAdd 0
    simp [dot]
  map_mul' a b := by
    change Multiplicative.ofAdd (dot v.toAdd (a.toAdd + b.toAdd)) =
      Multiplicative.ofAdd (dot v.toAdd a.toAdd + dot v.toAdd b.toAdd)
    simp only [dot, Prod.fst_add, Prod.snd_add, mul_add]
    congr 1
    ring

def count (v : Cube) (c : Axis) : ℕ :=
  ∑ i : Fin 5, if project v (points i) = c then 1 else 0

def rate (v : Cube) : ℕ :=
  if v = 1 then 25 else if ∀ c, count v c ≤ 2 then 1
  else if ∀ c, 1 ≤ count v c then 4 else 7

theorem independent : Function.Injective points := by
  unfold Function.Injective
  decide +kernel

theorem capacity_three : ∀ v : Cube, v ≠ 1 → ∀ c, count v c ≤ 3 := by
  decide +kernel

theorem rate_total : ∑ v : Cube, rate v ^ 2 = 1215 := by
  decide +kernel

theorem axis_card : Fintype.card Axis = 3 := by decide +kernel

theorem cube_card : Fintype.card Cube = 27 := by decide +kernel

theorem count_load (v : Cube) (c : Axis) :
    load (project v ∘ points) c = count v c := by
  rw [load, Fintype.card_subtype, card_filter]
  rfl

noncomputable section

theorem axis_injective (χ : Dual Axis) (hc : χ ≠ 0) : Function.Injective χ := by
  intro a b h
  by_contra hab
  apply hc
  have hn : χ b ≠ 0 := norm_ne_zero_iff.mp (by simp [χ.norm_apply])
  have he : χ (a - b) = 1 := by rw [AddChar.map_sub_eq_div, h, div_self hn]
  have hall : ∀ u v : Additive Axis, u ≠ 0 → v = 0 ∨ v = u ∨ v = u + u := by decide +kernel
  apply AddChar.ext
  intro v
  rcases hall (a-b) v (sub_ne_zero.mpr hab) with rfl|rfl|rfl <;>
    simp [he, AddChar.map_add_eq_mul]

theorem spectral_coordinates (χ : Dual Axis) (hc : χ ≠ 0) :
    Function.Bijective (fun v : Cube => liftChar (project v) χ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [AddChar.card_eq, Fintype.card_additive]⟩
  intro u v e
  have he (x : Fin 3 × Fin 3 × Fin 3) : dot u.toAdd x = dot v.toAdd x :=
    Multiplicative.ofAdd.injective (Additive.ofMul.injective (axis_injective χ hc
      (congrArg (fun f : Dual Cube => f (Additive.ofMul (Multiplicative.ofAdd x))) e)))
  apply Multiplicative.toAdd.injective
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [dot] using he (1,0,0)
  · simpa [dot] using he (0,1,0)
  · simpa [dot] using he (0,0,1)


theorem axis_bound (χ : Dual Axis) (hc : χ ≠ 0) (v : Cube) :
    ‖wave points (liftChar (project v) χ)‖ ^ 2 ≤ (rate v : ℝ) := by
  change ‖wave (project v ∘ points) χ‖ ^ 2 ≤ _
  unfold rate
  split
  · have h : ‖wave (project v ∘ points) χ‖ ≤ 5 := by
      unfold wave
      refine (norm_sum_le _ _).trans ?_
      simp [χ.norm_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
  next hv =>
    split
    next h =>
      have e := ternary_peak (project v ∘ points) axis_card 2 (by decide)
        (fun c => (count_load v c).le.trans (h c)) χ hc
      norm_num [budget, loss] at e ⊢
      linarith only [e]
    next =>
      split
      next h =>
        have e := floor_peak (project v ∘ points) 1
          (fun c => (h c).trans (count_load v c).ge) χ hc
        rw [axis_card, Fintype.card_fin] at e
        exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans (by norm_num)
      next =>
        have e := ternary_peak (project v ∘ points) axis_card 3 (by decide)
          (fun c => (count_load v c).le.trans (capacity_three v hv c)) χ hc
        norm_num [budget, loss] at e ⊢
        linarith only [e]

open scoped Classical in
theorem spectral_energy : mulEnergy points ≤ 45 := by
  have h : Nontrivial (Dual Axis) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [AddChar.card_eq, Fintype.card_additive, axis_card]
    decide)
  obtain ⟨χ,hc⟩ := exists_ne (0 : Dual Axis)
  let e := Equiv.ofBijective _ (spectral_coordinates χ hc)
  have he : ∑ ξ : Dual Cube, ‖wave points ξ‖ ^ 4 ≤ (1215 : ℝ) := by
    rw [← e.sum_comp (fun ξ => ‖wave points ξ‖ ^ 4), ← Nat.cast_ofNat (R := ℝ) (n := 1215),
      ← rate_total, Nat.cast_sum]
    refine sum_le_sum fun v _ => ?_
    rw [show 4 = 2 * 2 by rfl, pow_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (axis_bound χ hc v) _
  have hf := fourth_moment points
  rw [← add_sum_erase _ _ (mem_univ (0 : Dual Cube)), zeroWave, Complex.norm_natCast] at he
  rw [cube_card, Fintype.card_fin] at hf
  rw [Fintype.card_fin] at he
  norm_num at hf he
  have hu : (mulEnergy points : ℝ) ≤ 45 := by linarith only [hf, he]
  exact_mod_cast hu

/-- The quotient capacities force every unordered product to be distinct. -/
theorem exact_size :
    mulEnergy points = 45 ∧ #(univ.image (products points)) = 15 := by
  obtain ⟨h₁,h₂⟩ := product_defect points
  have h₃ := spectral_energy
  have h₄ := unordered_bound points
  norm_num [Nat.choose_two_right] at h₄
  rw [Fintype.card_fin] at h₁ h₂
  omega


/-- For comparison, pooling the three nonprincipal levels into a single
peak gives only this upper bound before rounding. -/
theorem single_peak : (27 : ℝ) * mulEnergy points ≤ 1395 := by
  have h : Nontrivial (Dual Axis) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [AddChar.card_eq, Fintype.card_additive, axis_card]
    decide)
  obtain ⟨χ,hc⟩ := exists_ne (0 : Dual Axis)
  have hp (ξ : Dual Cube) (hξ : ξ ≠ 0) : ‖wave points ξ‖ ≤ Real.sqrt 7 := by
    obtain ⟨v,rfl⟩ := (spectral_coordinates χ hc).surjective ξ
    have hv : v ≠ 1 := by
      intro e
      apply hξ
      apply AddChar.ext
      intro a
      change χ (Additive.ofMul (project v a.toMul)) = 1
      rw [e]
      change χ (Additive.ofMul (Multiplicative.ofAdd (dot 0 a.toMul.toAdd))) = 1
      rw [show dot 0 a.toMul.toAdd = 0 by simp [dot]]
      exact χ.map_zero_eq_one
    refine Real.le_sqrt_of_sq_le ((axis_bound χ hc v).trans ?_)
    unfold rate
    rw [ite_eq_right hv]
    split
    · norm_num
    · split <;> norm_num
  have he := mul_energy_bound points independent (Real.sqrt 7) hp
  rw [cube_card, Fintype.card_fin, Real.sq_sqrt (by norm_num)] at he
  norm_num at he
  exact he

end

end ModularTorus.FivePoints
