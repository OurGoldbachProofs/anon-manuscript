import ModularTorus.Remainder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ModularTorus
open Finset
open scoped Classical

variable {G S Q : Type} [Fintype S] [CommGroup G]

def products (x : S → G) (a : S × S) := x a.1 * x a.2

theorem wave_product (x : S → G) (χ : Dual G) : wave (products x) χ = wave x χ ^ 2 := by
  simp only [wave, products, Fintype.sum_prod_type, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    (χ.map_add_eq_mul (Additive.ofMul (x a)) (Additive.ofMul (x b))).trans (mul_comm _ _)

variable [Fintype G]

/-- Squaring representation counts counts ordered multiplicative quadruples. -/
def mulEnergy (x : S → G) : ℕ := ∑ z, load (products x) z ^ 2

theorem fourth_moment (x : S → G) :
    (Fintype.card G : ℝ) * mulEnergy x = (Fintype.card S : ℝ) ^ 4 +
      ∑ χ ∈ (univ : Finset (Dual G)).erase 0, ‖wave x χ‖ ^ 4 := by
  have eq : ∑ χ : Dual G, ‖wave (products x) χ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ z, (load (products x) z : ℝ) ^ 2 := by
    simp_rw [regroup]
    exact parseval _
  simp only [wave_product, norm_pow, ← pow_mul] at eq
  rw [← add_sum_erase _ _ (mem_univ (0 : Dual G)), zeroWave, Complex.norm_natCast] at eq
  unfold mulEnergy
  push_cast
  exact eq.symm

theorem mul_energy_bound (x : S → G) (hx : Function.Injective x)
    (R : ℝ) (h : ∀ χ : Dual G, χ ≠ 0 → ‖wave x χ‖ ≤ R) :
    (Fintype.card G : ℝ) * mulEnergy x ≤ (Fintype.card S : ℝ) ^ 4 +
      R ^ 2 * ((Fintype.card S : ℝ) * ((Fintype.card G : ℝ) - Fintype.card S)) := by
  rw [fourth_moment, ← fullMoment x hx, mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun χ hχ => ?_)
  rw [show 4 = 2 + 2 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h χ
    (mem_erase.mp hχ).1) 2) (sq_nonneg _)

theorem empty_load (f : S → Q) (z : Q) (h : ∀ a, f a ≠ z) : load f z = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun a => h a.val a.property⟩

theorem count_image [Fintype Q] [DecidableEq Q] (f : S → Q) :
    ∑ z ∈ univ.image f, load f z = Fintype.card S := by
  rw [← total f]
  refine sum_subset (subset_univ _) fun z _ hz => ?_
  exact empty_load f z fun a ha => hz (mem_image.mpr ⟨a, mem_univ _, ha⟩)

variable [DecidableEq G]
theorem cauchy_product (x : S → G) :
    Fintype.card S ^ 4 ≤ #(univ.image (products x)) * mulEnergy x := by
  let U := univ.image (products x)
  have e := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) (load (products x))
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at e
  rw [show U = univ.image (products x) from rfl, count_image, Fintype.card_prod,
    ← sq, ← pow_mul] at e
  exact e.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

theorem cauchy_ratio [Nonempty S] (x : S → G) :
    (Fintype.card S : ℝ) ^ 4 / mulEnergy x ≤ #(univ.image (products x)) := by
  have e := cauchy_product x
  have hp : 0 < mulEnergy x :=
    Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at e
      exact (not_lt.mpr e) (pow_pos Fintype.card_pos _)
  apply (div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < mulEnergy x)).mpr
  exact_mod_cast e

def saturation (x : S → G) (T : G →* G) : Finset G :=
  {g | QuotientGroup.mk' T.range g ∈ univ.image (label x T)}

theorem mem_saturation (x : S → G) (T : G →* G) (g : G) :
    g ∈ saturation x T ↔ ∃ i, ∃ h ∈ T.range, g = x i * h := by
  simp only [saturation, mem_filter, mem_univ, true_and, mem_image, label]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, (x i)⁻¹ * g, QuotientGroup.eq.mp h, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨i,h,hh,rfl⟩
    exact ⟨i, QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using hh)⟩

theorem saturation_card (x : S → G) (T : G →* G) :
    #(saturation x T) = Fintype.card T.range * #(univ.image (label x T)) := by
  let D := univ.image (label x T)
  let f := QuotientGroup.mk' T.range
  choose r hr using (fun a : D => QuotientGroup.mk'_surjective T.range a.val)
  have ht (a : D) : f (r a) = a.val := hr a
  let pos : saturation x T → D := fun g => ⟨f g.val, (mem_filter.mp g.property).2⟩
  let e : saturation x T ≃ T.range × D := {
    toFun := fun g => (⟨(r (pos g))⁻¹ * g.val, QuotientGroup.eq.mp (ht (pos g))⟩, pos g)
    invFun := fun p => ⟨r p.2 * p.1.val, mem_filter.mpr ⟨mem_univ _, by
      have eq : f (r p.2) = f (r p.2 * p.1.val) :=
        QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using p.1.property)
      rw [← eq, ht]
      exact p.2.property⟩⟩
    left_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _)
    right_inv := by
      rintro ⟨h,a⟩
      have eq : f (r a) = f (r a * h.val) :=
        QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using h.property)
      have ep : ∀ hmem, pos ⟨r a * h.val, hmem⟩ = a := fun _ =>
        Subtype.ext (eq.symm.trans (ht a))
      have eqv : ∀ hm, (r (pos ⟨r a * h.val, hm⟩))⁻¹ * (r a * h.val) = h.val := by
        intro hm
        rw [ep hm, inv_mul_cancel_left]
      exact Prod.ext (Subtype.ext (eqv _)) (ep _) }
  simpa only [Fintype.card_coe, Fintype.card_prod, D] using Fintype.card_congr e

theorem saturation_bound (x : S → G) (T : G →* G) (b : ℕ) (hb : 0 < b)
    (h : ∀ c, load (label x T) c ≤ b) :
    Fintype.card T.range * ((Fintype.card S + b - 1) / b) ≤ #(saturation x T) := by
  rw [saturation_card]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  have h' : Fintype.card S ≤ #(univ.image (label x T)) * b := by
    rw [← count_image (label x T)]
    simpa using sum_le_sum (s := univ.image (label x T)) fun c _ => h c
  omega

end ModularTorus
