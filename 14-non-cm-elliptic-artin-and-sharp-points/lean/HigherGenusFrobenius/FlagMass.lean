import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.FlagMass

/-- Free coordinates for the diagonal block, two symmetric blocks and multiplier. -/
abbrev LieChart (F : Type) (g : ℕ) :=
  (Fin g × Fin g → F) × (Fin (g * (g + 1) / 2) → F) ×
    (Fin (g * (g + 1) / 2) → F) × F

theorem twice_triangle (g : ℕ) : 2 * (g * (g + 1) / 2) = g * (g + 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd g with h|h
  · exact dvd_mul_of_dvd_left h.two_dvd _
  · exact dvd_mul_of_dvd_right h.add_one.two_dvd _

theorem lie_rank (F : Type) [Field F] (g : ℕ) :
    Module.finrank F (LieChart F g) = 2*g^2 + g + 1 := by
  simp only [LieChart, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_prod, Fintype.card_fin]
  have h := twice_triangle g
  nlinarith only [h]

def basisCount (q g : ℕ) : ℕ :=
  q^(g^2) * ∏ j ∈ Finset.range g, (q^(2*(j+1)) - 1)

theorem extend_pair (q g : ℕ) :
    basisCount q (g+1) = basisCount q g * (q^(2*(g+1)) - 1) * q^(2*g+1) := by
  unfold basisCount
  rw [Finset.prod_range_succ, show (g+1)^2 = g^2+(2*g+1) by ring, pow_add]
  ring

def groupCount (q g : ℕ) : ℕ := (q-1) * basisCount q g

def torusCount (q g : ℕ) : ℕ := (q-1)^(g+1)

def borelCount (q g : ℕ) : ℕ := q^(g^2) * torusCount q g

def flagCount (q g : ℕ) : ℕ :=
  ∏ j ∈ Finset.range g, ∑ k ∈ Finset.range (2*(j+1)), q^k

theorem chart_count (g : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card ((Fin g × Fin g → F) × (Fin (g+1) → Fˣ)) =
      borelCount (Fintype.card F) g := by
  classical
  simp [Fintype.card_units, borelCount, torusCount, pow_two]

theorem flag_ratio (q g : ℕ) (hq : 1 ≤ q) :
    borelCount q g * flagCount q g = groupCount q g := by
  have hp : (q - 1)^g * flagCount q g =
      ∏ j ∈ Finset.range g, (q^(2*(j+1)) - 1) := by
    unfold flagCount
    rw [← Finset.card_range g, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_comm, geom_sum_mul_of_one_le hq]
  unfold borelCount torusCount groupCount basisCount
  rw [← hp, pow_succ]
  ring

/-- A full orbit map, each fibre parametrized by the centralizer. -/
theorem orbit_ratio {G C Z : Type} [Fintype G] [Fintype C] [Fintype Z]
    (orbit : G → C) (fib : ∀ c, {g // orbit g = c} ≃ Z) :
    Fintype.card G = Fintype.card C * Fintype.card Z := by
  let e : G ≃ C × Z := (Equiv.sigmaFiberEquiv orbit).symm.trans
    ((Equiv.sigmaCongrRight fib).trans (Equiv.sigmaEquivProd C Z))
  rw [Fintype.card_congr e, Fintype.card_prod]

/-- Sum of the unnormalised induced test, extended by zero off the subgroup. -/
theorem conjugation_mass {G : Type} [Group G] [Fintype G] (f : G → ℚ) :
    (∑ g : G, ∑ x : G, f (x * g * x⁻¹)) = Fintype.card G * ∑ g : G, f g := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x : G, ∑ g : G, f g := by
      apply Finset.sum_congr rfl
      intro x _
      exact Equiv.sum_comp ((Equiv.mulLeft x).trans (Equiv.mulRight x⁻¹)) f
    _ = _ := by simp

theorem orbit_witness {G : Type} [Group G] [Fintype G] (B : Subgroup G)
    (f : G → ℚ) (g x : G) (h : ∀ b : B, 1 ≤ f ((b:G) * (x*g*x⁻¹) * (b:G)⁻¹))
    (hn : ∀ a, 0 ≤ f a) [Fintype B] :
    (Fintype.card B : ℚ) ≤ ∑ a : G, f (a * g * a⁻¹) := by
  classical
  let e : B ↪ G := ⟨fun b => (b:G)*x, fun b c eq => Subtype.ext (mul_right_cancel eq)⟩
  calc
    _ = ∑ _b : B, (1:ℚ) := by simp
    _ ≤ ∑ b : B, f (e b * g * (e b)⁻¹) := by
      apply Finset.sum_le_sum
      intro b _
      change 1 ≤ f ((b:G)*x*g*((b:G)*x)⁻¹)
      rw [mul_inv_rev]
      simpa only [mul_assoc] using h b
    _ ≤ _ := by
      rw [← Finset.sum_map Finset.univ e (fun a => f (a * g * a⁻¹))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hn _)

theorem rank_book (g : ℕ) :
    (2*g^2+g+1 = (g^2+g+1)+g^2) ∧
    (g^2+g+1 = g^2+(g+1)) ∧
    (2*g^2+g+1 = (g^2+1)+2*(g*(g+1)/2)) := by
  have h := twice_triangle g
  refine ⟨by ring, by ring, ?_⟩
  rw [h]
  ring

/-- The common multiplier makes the equality of two elliptic traces a union of two subtori. -/
theorem twin_factors {F : Type} [Field F] (u v m : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    u + m/u = v + m/v ↔ u = v ∨ u*v = m := by
  have e : (u + m/u - (v + m/v)) * (u*v) = (u-v)*(u*v-m) := by
    field_simp
    ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right (mul_ne_zero hu hv), e,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem surface_factors {F : Type} [Field F] (u v m : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    u + m/u + (v + m/v) = 0 ↔ u = -v ∨ u*v = -m := by
  have e := twin_factors u (-v) m hu (neg_ne_zero.mpr hv)
  rw [div_neg, ← neg_add, mul_neg, neg_eq_iff_eq_neg] at e
  rw [← eq_neg_iff_add_eq_zero]
  exact e

end HigherGenusFrobenius.FlagMass
