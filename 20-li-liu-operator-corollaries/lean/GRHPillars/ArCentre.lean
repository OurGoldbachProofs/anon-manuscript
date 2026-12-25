module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.ArParseval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open scoped Classical
open Finset

namespace Ar

/- Adapted from goldbach-proofs (Apache-2.0),
Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.DoubleParseval,
A_sumPrimitive and A_ramanujan_range. -/

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Sum of the primitive n-th roots of unity. -/
theorem primitive_sum (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (μ n : ℂ) := by
  classical
  let F : ArithmeticFunction ℂ := ⟨fun k => ∑ z ∈ primitiveRoots k ℂ, z, by simp⟩
  have hF : F * (ζ : ArithmeticFunction ℂ) = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k
      simp
    let : NeZero k := ⟨hk⟩
    have hk' := Nat.pos_of_ne_zero hk
    let z := Complex.exp (2 * Real.pi * Complex.I / k)
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
    rw [coe_mul_zeta_apply]
    change (∑ i ∈ k.divisors, ∑ t ∈ primitiveRoots i ℂ, t) = _
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ j ∈ Finset.range k, z ^ j) = ∑ t ∈ nthRootsFinset k (1 : ℂ), t := by
      apply Finset.sum_bij (fun j _ => z ^ j)
      · intro j _
        apply (mem_nthRootsFinset hk' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hk' _).mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, he⟩
      · intros
        rfl
    rw [← hall]
    by_cases h : k = 1
    · subst k
      simp
    · rw [hz.geom_sum_eq_zero (by omega)]
      simp [h]
  have hμ : F = (μ : ArithmeticFunction ℂ) := by
    calc
      F = (F * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
        rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
      _ = _ := by rw [hF, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℂ => f n) hμ

/-- Ramanujan sum over reduced residues in range q, at a coprime numerator. -/
theorem reduced_sum (q h : ℕ) (hq : 0 < q) (hh : h.Coprime q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase ((h : ℝ) * a / q)) = (μ q : ℂ) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let θ : ℂ := 2 * Real.pi * Complex.I * ((h : ℂ) / q)
  have hz : IsPrimitiveRoot (Complex.exp θ) q :=
    Complex.isPrimitiveRoot_exp_of_coprime h q hq.ne' hh
  rw [← primitive_sum q]
  apply Finset.sum_bij (fun i _ => Complex.exp θ ^ i)
  · intro i hi
    exact (mem_primitiveRoots hq).mpr (hz.pow_of_coprime i (Finset.mem_filter.mp hi).2)
  · intro i hi j hj
    exact hz.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  · intro x hx
    obtain ⟨i, hi, hc, he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hq).mp hx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc⟩, he⟩
  · intro i _
    rw [phase, ← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring

theorem average_quotient {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (p : G →* H) (hp : Function.Surjective p) (f : H → ℂ) :
    (∑ x, f (p x)) / Fintype.card G = (∑ y, f y) / Fintype.card H := by
  have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply (div_eq_div_iff hg hh).mpr
  calc
    _ = ∑ y : H, ∑ x : G, f (y * p x) := by
      rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      refine sum_congr rfl fun y _ => ?_
      obtain ⟨z, rfl⟩ := hp y
      symm
      exact Fintype.sum_equiv (Equiv.mulLeft z) _ _ (fun x => by simp)
    _ = _ := by
      rw [sum_comm, mul_comm _ (Fintype.card G : ℂ), ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.mulRight (p x)) _ _ (fun _ => rfl)

theorem centre_units {q : ℕ} [NeZero q] (a : ℕ) :
    centre q a = (∑ x : (ZMod q)ˣ, ZMod.stdAddChar ((x : ZMod q) * (a : ZMod q))) /
      Fintype.card (ZMod q)ˣ := by
  rw [cen_eq, ZMod.card_units_eq_totient, ← sum_filter]
  congr 1
  symm
  refine sum_bij (fun x _ => (x : ZMod q)) (fun x _ => mem_filter.mpr ⟨mem_univ _, x.isUnit⟩)
    (fun _ _ _ _ e => Units.ext e) ?_ (fun _ _ => rfl)
  intro y hy
  exact ⟨(mem_filter.mp hy).2.unit, mem_univ _, rfl⟩

theorem centre_scale {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q) (a b : ℕ)
    (hab : (a : ℝ) / q = (b : ℝ) / d) : centre q a = centre d b := by
  rw [centre_units, centre_units]
  refine Eq.trans ?_ (average_quotient _ (ZMod.unitsMap_surjective hd)
    (fun y : (ZMod d)ˣ => ZMod.stdAddChar ((y : ZMod d) * (b : ZMod d))))
  apply congrArg (fun z : ℂ => z / (Fintype.card (ZMod q)ˣ : ℂ))
  refine sum_congr rfl fun x _ => ?_
  have hmod : ((x.val.val : ℕ) : ZMod d) = (ZMod.unitsMap hd x : ZMod d) := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  calc
    _ = phase (x.val.val * ((a:ℝ) / q)) := by rw [phase_eq, ZMod.natCast_zmod_val]
    _ = _ := by rw [hab, phase_eq, hmod]

end Ar

/-- The normalized unit average depends only on the reduced denominator.
This includes the zero numerator, with reduced denominator one. -/
theorem centre_moebius (q a : ℕ) (hq : 0 < q) :
    let d := q / Nat.gcd a q
    centre q a = (ArithmeticFunction.moebius d : ℂ) / d.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  let g := Nat.gcd a q
  let b := a / g
  let d := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hq
  have hq' : g * d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right a q)
  have ha' : g * b = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hq'.symm ▸ hq)
  let : NeZero d := ⟨hd.ne'⟩
  have he : (a:ℝ) / q = (b:ℝ) / d := by
    rw [← ha', ← hq', Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hg.ne')
  have hbd : b.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  change centre q a = (ArithmeticFunction.moebius d : ℂ) / d.totient
  rw [Ar.centre_scale (d := d) (by exact ⟨g, by rw [mul_comm, hq']⟩) a b he,
    centre, Ar.reduced_sum d b hd hbd]

end
end GRHPillars
