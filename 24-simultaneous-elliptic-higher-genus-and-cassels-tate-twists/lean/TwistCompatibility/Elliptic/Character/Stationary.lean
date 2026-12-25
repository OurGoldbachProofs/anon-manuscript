import TwistCompatibility.Elliptic.Character.Directions

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Finset TwistCompatibility.Upstream.Frequency
open scoped Classical

theorem nonvanishing_orbit {U V : Type} [AddCommGroup U] [Fintype U] [Fintype V]
    [Nonempty V] (F : U → ℤ) (d : V → U) (h : ∑ z, F z ≠ 0) :
    ∃ z, ∑ v, F (z + d v) ≠ 0 := by
  have hm : ∑ z, ∑ v, F (z + d v) ≠ 0 := by
    rw [sum_comm]
    have he (v : V) : ∑ z, F (z + d v) = ∑ z, F z := Equiv.sum_comp (Equiv.addRight (d v)) F
    simp only [he, sum_const, card_univ, nsmul_eq_mul]
    exact mul_ne_zero (by positivity) h
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hm
  exact ⟨z,hz⟩

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

theorem negative_character (x : K) (h : x ≠ 0) : ∃ c, χ (c*x) = -1 := by
  by_contra! hn
  have he (c : K) : χ (c*x) = 1 :=
    ((abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (χ_abs (c*x))).resolve_right (hn c)
  have hz := orth1 x
  simp [he,h] at hz

variable {ι ο : Type} [Fintype ι]

theorem character_vanish (S : Submodule K (ι → K)) [Fintype S] (z : ι → K)
    (h : ∑ u : S, χ (u.val ⬝ᵥ z) ≠ 0) : ∀ u : S, u.val ⬝ᵥ z = 0 := by
  intro u
  by_contra hn
  obtain ⟨c,hc⟩ := negative_character _ hn
  exact h (cancel_shift _ (c • u) fun w => by
    change χ ((w.val + c • u.val) ⬝ᵥ z) = -χ (w.val ⬝ᵥ z)
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, χ_add, hc, mul_neg_one])

variable (D : System ι ο K)

/-- Average only along bottomSpace directions preserving the two outputs.
The two summands separate because the bottomSpace principal block is zero. -/
theorem orbit_formula [Fintype D.motion] (t s x y : ι → K) (hs : ∀ i, s i^2 = t i) :
    (∑ u : D.motion, ∑ v : D.motion, D.term t (x+u.val,y+v.val)) =
      if D.accepts x y then
        χ (D.bilinearPhase t s x y) *
        (∑ u : D.motion, χ (u.val ⬝ᵥ (D.M t *ᵥ y + D.dx t s))) *
        (∑ v : D.motion, χ (v.val ⬝ᵥ (D.M t *ᵥ x + D.dy t s)))
      else 0 := by
  simp only [term, D.translated, D.trace_phase t s _ _ hs, D.translate_phase]
  split
  · rename_i ha
    simp only [χ_add, ← mul_sum, ← sum_mul]
  · rename_i ha
    simp

theorem stationary (t s : ι → K) (hs : ∀ i, s i^2 = t i) (h : D.contribution t ≠ 0) :
    ∃ x y, D.accepts x y ∧
      (∀ u : D.motion, u.val ⬝ᵥ (D.M t *ᵥ y + D.dx t s) = 0) ∧
      (∀ v : D.motion, v.val ⬝ᵥ (D.M t *ᵥ x + D.dy t s) = 0) := by
  let : Fintype D.motion := Fintype.ofFinite _
  let d : D.motion × D.motion → (ι → K) × (ι → K) := fun w => (w.1.val,w.2.val)
  obtain ⟨⟨x,y⟩,hz⟩ := nonvanishing_orbit (D.term t) d h
  rw [Fintype.sum_prod_type] at hz
  change (∑ u : D.motion, ∑ v : D.motion, D.term t (x+u.val,y+v.val)) ≠ 0 at hz
  rw [D.orbit_formula t s x y hs] at hz
  split at hz
  · rename_i ha
    refine ⟨x,y,ha,character_vanish _ _ ?_,character_vanish _ _ ?_⟩
    · intro hu; rw [hu,mul_zero,zero_mul] at hz; exact hz rfl
    · intro hv; rw [hv,mul_zero] at hz; exact hz rfl
  · exact False.elim (hz rfl)

theorem nonzero_feasible [Fintype ο] (t : ι → K) (h : D.contribution t ≠ 0) :
    D.feasible t := by
  obtain ⟨s,hs⟩ := roots t
  obtain ⟨x,y,ha,hdx,hdy⟩ := D.stationary t s hs h
  obtain ⟨v,hv⟩ := D.multipliers _ hdy
  obtain ⟨w,hw⟩ := D.multipliers _ hdx
  refine ⟨s,x,y,v,w,hs,ha.1,ha.2.1,fun i hi => ⟨ha.2.2 i hi, ?_, ?_⟩⟩
  · rw [border, fromBlocks_mulVec]
    change (D.M t *ᵥ x) i + (D.Rᵀ *ᵥ v) i + t i * D.c i + (D.Yᵀ *ᵥ s) i = 0
    rw [hv i hi, dy, Pi.add_apply, Pi.add_apply, Pi.mul_apply]
    rw [add_assoc, ← add_assoc ((D.M t *ᵥ x) i), CharTwo.add_self_eq_zero,
      zero_add, CharTwo.add_self_eq_zero]
  · rw [border, fromBlocks_mulVec]
    change (D.M t *ᵥ y) i + (D.Rᵀ *ᵥ w) i + t i * D.d i + (D.Xᵀ *ᵥ s) i = 0
    rw [hw i hi, dx, Pi.add_apply, Pi.add_apply, Pi.mul_apply]
    rw [add_assoc, ← add_assoc ((D.M t *ᵥ y) i), CharTwo.add_self_eq_zero,
      zero_add, CharTwo.add_self_eq_zero]

end TwistCompatibility.Elliptic.Phase.System
