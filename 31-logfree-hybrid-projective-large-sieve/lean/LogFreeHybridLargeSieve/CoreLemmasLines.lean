import LogFreeHybridLargeSieve.CoreLemmasCharts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

variable {q : ℕ} [NeZero q] {α : Type} [DecidableEq α]

theorem multiplicativeRows (χ : α → DirichletCharacter ℂ q) (hi : Function.Injective χ)
    (a b : α) : corr (fun i => χ a i) (fun i => χ b i) =
      if a = b then (q.totient : ℂ) else 0 := by
  simp only [corr, MulChar.star_apply', ← MulChar.mul_apply]
  split
  · subst b
    rw [inv_mul_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  next h =>
    exact MulChar.sum_eq_zero_of_ne_one (fun e => h (hi (inv_mul_eq_one.mp e)))

theorem additiveRows (χ : α → AddChar (ZMod q) ℂ) (hi : Function.Injective χ)
    (a b : α) : corr (fun i => χ a i) (fun i => χ b i) =
      if a = b then (q : ℂ) else 0 := by
  have hp : 0 < ringChar (ZMod q) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos q
  have e (i : ZMod q) : star (χ a i) * χ b i = ((χ a)⁻¹ * χ b) i := by
    change (starRingEnd ℂ) (χ a i) * χ b i = _
    rw [AddChar.starComp_apply hp]
    rfl
  simp only [corr, e]
  split
  · subst b
    rw [inv_mul_cancel]
    simp
  next h =>
    exact AddChar.sum_eq_zero_of_ne_one (fun eq => h (hi (inv_mul_eq_one.mp eq)))

def meanLine (x : ZMod q → ℂ) (inf : ℂ) := (inf + ∑ i, x i) / ((q : ℂ)+1)

def projectivePrime (x : ZMod q → ℂ) (inf : ℂ) :=
  energy (fun i => x i - meanLine x inf) + ‖inf - meanLine x inf‖^2

variable [Fintype α]

theorem offConstants (f : α → ZMod q → ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ a b, corr (f a) (f b) = if a = b then (r : ℂ) else 0)
    (hm : ∀ a, ∑ i, f a i = 0) (x : ZMod q → ℂ) (inf : ℂ) :
    (∑ a, ‖corr (f a) x‖^2)/r ≤ projectivePrime x inf := by
  refine le_trans (chart f x (fun i => x i - meanLine x inf) r hr h ?_)
    (le_add_of_nonneg_right (sq_nonneg _))
  intro a
  simp only [corr, sub_sub_cancel, ← Finset.sum_mul, ← star_sum, hm, star_zero, zero_mul]

theorem primeCharts (x : ZMod q → ℂ) (inf : ℂ)
    (χ : α → DirichletCharacter ℂ q) (hi : Function.Injective χ)
    (hc : ∀ a, χ a ≠ 1) {β : Type} [Fintype β] [DecidableEq β]
    (ψ : β → AddChar (ZMod q) ℂ) (hj : Function.Injective ψ) (hp : ∀ b, ψ b ≠ 1) :
    max ((∑ a, ‖corr (fun i => χ a i) x‖^2) / q.totient)
      ((∑ b, ‖corr (fun i => ψ b i) x‖^2) / q) ≤ projectivePrime x inf := by
  have hq := NeZero.pos q
  have ht := Nat.totient_pos.mpr hq
  exact max_le
    (offConstants _ _ (by positivity) (multiplicativeRows χ hi)
      (fun a => MulChar.sum_eq_zero_of_ne_one (hc a)) x inf)
    (offConstants _ _ (by positivity) (additiveRows ψ hj)
      (fun b => AddChar.sum_eq_zero_of_ne_one (hp b)) x inf)
end LogFreeHybridLargeSieve
