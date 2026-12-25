module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.Interfaces

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Ar
noncomputable section
open scoped Classical
open Finset

/- The two projections follow the argument of LinnikK3GrhOutsideL2Mass/DoubleParseval
in goldbach-proofs. We use the full set of numerators and keep the unit average
as a finite sum throughout. -/

theorem gram_energy {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : α → ℂ) (u : ι → α → ℂ) (m : ℝ)
    (h : ∀ x, f x ≠ 0 → ∀ y, (∑ i, star (u i x) * u i y) =
      if x = y then (m : ℂ) else 0) :
    (∑ i, ‖∑ x, f x * u i x‖ ^ 2) = m * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul',
    ← Complex.star_def, star_sum, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  by_cases hx : f x = 0
  · simp [hx]
  calc
    _ = ∑ y, star (f x) * f y * (∑ i, star (u i x) * u i y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [star_mul]
      ring
    _ = _ := by
      simp_rw [h x hx]
      simp [mul_comm]

theorem sum_range_zmod {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (F : ZMod q → M) : (∑ a ∈ range q, F (a : ZMod q)) = ∑ x, F x := by
  refine sum_bij (fun a _ => (a : ZMod q)) (fun a _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)]
    exact id
  · exact fun x _ => ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

theorem phase_eq {q : ℕ} [NeZero q] (n a : ℕ) :
    phase (n * ((a:ℝ) / q)) = ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((n * a : ℕ) : ℤ)
  push_cast at h
  rw [h]
  unfold phase
  congr 1
  push_cast
  ring

theorem add_energy {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a ∈ range q, ‖∑ x, f x * ZMod.stdAddChar (x * (a : ZMod q))‖ ^ 2) =
      (q : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  rw [sum_range_zmod (q := q) (fun a => ‖∑ x, f x * ZMod.stdAddChar (x * a)‖ ^ 2)]
  refine gram_energy f (fun a x => ZMod.stdAddChar (x * a)) q ?_
  intro x _ y
  calc
    _ = ∑ a, ZMod.stdAddChar (a * (y - x)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      simp only [sub_eq_zero, eq_comm (a := y), Complex.ofReal_natCast]
      split <;> simp

theorem mul_energy {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x, f x ≠ 0 → IsUnit x) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ x, f x * χ x‖ ^ 2) =
      (q.totient : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  refine gram_energy f (fun χ : DirichletCharacter ℂ q => fun x => χ x) q.totient ?_
  intro x hx y
  have hstar (χ : DirichletCharacter ℂ q) : star (χ x) = χ x⁻¹ := by
    obtain ⟨u, hu⟩ := hf x hx
    rw [← hu, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [hstar]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hf x hx), Complex.ofReal_natCast]

theorem cen_eq {q : ℕ} [NeZero q] (a : ℕ) :
    centre q a = (∑ x : ZMod q, if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q))
      else 0) / q.totient := by
  unfold centre
  rw [← sum_range_zmod (q := q), sum_filter]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [ZMod.isUnit_iff_coprime, ← phase_eq, ← mul_div_assoc, mul_comm (a : ℝ)]

theorem char_centre {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℂ) :
    t / q.totient * (∑ x, if IsUnit x then χ x else 0) =
      (if χ = 1 then 1 else 0) * t := by
  have hu (x : ZMod q) : (if IsUnit x then χ x else 0) = χ x := by
    by_cases hx : IsUnit x
    · simp [hx]
    · simp [hx, χ.map_nonunit hx]
  simp_rw [hu]
  by_cases hc : χ = 1
  · have hφ : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    rw [hc, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, div_mul_cancel₀ _ hφ]
    simp
  · simp [hc, MulChar.sum_eq_zero_of_ne_one hc]

/-- The character and additive transforms diagonalize the same centered vector.
The coefficient in the principal character subtracts the entire reference sum. -/
theorem unit_energy (q : ℕ) [NeZero q] (S : Finset ℕ) (c : ℕ → ℂ) (t : ℂ)
    (hc : ∀ n ∈ S, c n ≠ 0 → n.Coprime q) :
    (∑ a ∈ range q, ‖(∑ n ∈ S, c n * phase (n * ((a : ℝ) / q))) - centre q a * t‖ ^ 2) =
      (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
        ‖(∑ n ∈ S, c n * χ n) - (if χ = 1 then 1 else 0) * t‖ ^ 2 := by
  let f : ZMod q → ℂ := fun x =>
    (∑ n ∈ S, if (n : ZMod q) = x then c n else 0) - (if IsUnit x then t / q.totient else 0)
  have support (x : ZMod q) (hx : f x ≠ 0) : IsUnit x := by
    by_contra hu
    apply hx
    simp only [f, hu, ↓reduceIte, sub_zero]
    refine sum_eq_zero fun n hn => ?_
    split_ifs with he
    · by_contra h
      exact hu (he ▸ (ZMod.isUnit_iff_coprime n q).mpr (hc n hn h))
    · rfl
  have evaluate (g : ZMod q → ℂ) :
      (∑ x, f x * g x) =
      (∑ n ∈ S, c n * g (n : ZMod q)) - t / q.totient * (∑ x, if IsUnit x then g x else 0) := by
    simp only [f, sub_mul, sum_sub_distrib, sum_mul]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      simp [ite_mul]
    · rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
  have hadd (a : ℕ) :
      (∑ n ∈ S, c n * phase (n * ((a : ℝ) / q))) - centre q a * t =
        ∑ x, f x * ZMod.stdAddChar (x * (a : ZMod q)) := by
    rw [evaluate (fun x => ZMod.stdAddChar (x * (a : ZMod q))), cen_eq]
    simp_rw [phase_eq (q := q)]
    ring
  have hmul (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ S, c n * χ n) - (if χ = 1 then 1 else 0) * t =
        ∑ x, f x * χ x := by
    rw [evaluate χ, char_centre]
  have hφ : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp_rw [hadd, hmul]
  rw [add_energy f, mul_energy f support, ← mul_assoc, div_mul_cancel₀ _ hφ]

end
end GRHPillars.Ar
