module

public import GRHCanon.QuadraticSums
public import GRHPillars.ArGrid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.MV
noncomputable section
open GRHPillars GRHPillars.Ar Finset DirichletCharacter
open scoped Classical

variable {q r n m : ℕ} {χ : DirichletCharacter ℂ q}

theorem lift_value (χ : DirichletCharacter ℂ q) (h : q ∣ r) (hn : n.Coprime r) :
    changeLevel h χ n = χ n := by
  have hu := (ZMod.isUnit_iff_coprime n r).mpr hn
  simpa only [IsUnit.unit_spec, ZMod.cast_natCast h] using χ.changeLevel_eq_cast_of_dvd h hu.unit

def joint (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :=
  changeLevel (dvd_mul_right q r) χ * changeLevel (dvd_mul_left r q) ψ

theorem joint_apply (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (p : ℕ) :
    joint χ ψ p = χ p * ψ p := by
  rw [joint, MulChar.mul_apply]
  by_cases h : p.Coprime (q*r)
  · rw [lift_value _ _ h,lift_value _ _ h]
  · have h0 := mt (ZMod.isUnit_iff_coprime p (q*r)).mp h
    rw [MulChar.map_nonunit _ h0,zero_mul]
    rw [Nat.coprime_mul_iff_right,not_and_or] at h
    rcases h with h | h
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p q).mp h),zero_mul]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p r).mp h),mul_zero]

variable [NeZero q] [NeZero r]

theorem joint_ne (hχ : χ.IsPrimitive) (hr : r < q) (ψ : DirichletCharacter ℂ r) :
    joint χ ψ ≠ 1 := by
  intro h
  have he := congrArg conductor (eq_inv_of_mul_eq_one_left h)
  rw [conductor_inv, conductor_changeLevel, conductor_changeLevel, show χ.conductor = q from hχ] at he
  exact hr.not_ge (he ▸ Nat.le_of_dvd (NeZero.pos r) ψ.conductor_dvd_level)

omit [NeZero q] in
theorem projection (S : Finset ℕ) (c : ℕ → ℂ) {b : ℕ} (hb : b < r)
    (hc : ∀ n ∈ S, c n ≠ 0 → n.Coprime r) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ψ : DirichletCharacter ℂ r, ‖∑ p ∈ S, c p * ψ p‖ ≤ B) :
    ‖∑ p ∈ S, c p * phase (p * ((b:ℝ)/r))‖ ≤ Real.sqrt r * B := by
  have he := unit_energy r S c 0 hc
  simp only [mul_zero, sub_zero] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (single_le_sum (f := fun a : ℕ => ‖∑ p ∈ S, c p * phase (p * ((a:ℝ)/r))‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hb)).trans (he.le.trans ?_)
  have hp : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (B^2)
    (fun ψ _ => pow_le_pow_left₀ (norm_nonneg _) (h ψ) _)) (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul,card_univ, ← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,
    ← mul_assoc,div_mul_cancel₀ _ hp]

theorem joint_bound (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (hr : r < q)
    (hm : m ≤ n) (hn : n ≤ q) (hn4 : 4 ≤ n) (ψ : DirichletCharacter ℂ r) :
    ‖∑ p ∈ m.primesLE, joint χ ψ p‖ ≤ 3 * 10^17 * Real.sqrt n * Real.log (3 * (q:ℝ)) := by
  have hl := one_le_log (show (4:ℝ) ≤ 3 * q by exact_mod_cast (by omega : 4 ≤ 3*q))
  have hn' : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases h4 : 4 ≤ m
  · have h := prime_character_sum hg _ (joint_ne hχ hr ψ) (by exact_mod_cast h4 : (4:ℝ) ≤ m)
    rw [Nat.floor_natCast] at h
    have hm0 : 0 < m := by omega
    have hqr0 : 0 < q*r := NeZero.pos _
    have hlog : Real.log (3 * (↑(q*r:ℕ):ℝ) * m) ≤ 3 * Real.log (3 * (q:ℝ)) := by
      refine (Real.log_le_log (by positivity) (show (3:ℝ) * ↑(q*r:ℕ) * m ≤ (3 * (q:ℝ))^3 from ?_)).trans_eq
        (by rw [Real.log_pow]; norm_num)
      push_cast
      calc
        _ ≤ 3 * ((q:ℝ)*q)*q := by gcongr; omega
        _ ≤ _ := by ring_nf; gcongr; norm_num
    refine h.trans ?_
    rw [show 3 * (10:ℝ)^17 * Real.sqrt n * Real.log (3 * (q:ℝ)) =
      10^17 * Real.sqrt n * (3 * Real.log (3 * (q:ℝ))) by ring]
    have h0 : 0 ≤ Real.log (3 * (↑(q*r:ℕ):ℝ) * m) :=
      Real.log_nonneg (by
        have hqr : 1 ≤ (↑(q*r:ℕ):ℝ) := Nat.one_le_cast.mpr hqr0
        have : (4:ℝ) ≤ m := by exact_mod_cast h4
        nlinarith)
    gcongr
  · refine (Splitting.trivial_bound (joint χ ψ) m).trans ?_
    exact (show (m:ℝ) ≤ 4 by exact_mod_cast (by omega : m ≤ 4)).trans
      (le_trans (by norm_num : (4:ℝ) ≤ 3 * 10^17 * 1 * 1) (by gcongr))

theorem rational_prime (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (hr : r < q)
    (hm : m ≤ n) (hn : n ≤ q) (hn4 : 4 ≤ n) {b : ℕ} (hb : b < r) :
    ‖∑ p ∈ m.primesLE, χ p * phase (p * ((b:ℝ)/r))‖ ≤
      Real.sqrt r * (3 * 10^17 * Real.sqrt n * Real.log (3 * (q:ℝ))) + r := by
  have hl := one_le_log (show (4:ℝ) ≤ 3 * q by exact_mod_cast (by omega : 4 ≤ 3*q))
  let f (p : ℕ) := χ p * phase (p * ((b:ℝ)/r))
  have he := sum_filter_add_sum_filter_not m.primesLE (fun p => p.Coprime r) f
  rw [← he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply projection _ (fun n => χ n) hb (fun _ hp _ => (mem_filter.mp hp).2)
      (by have : 0 < Real.log (3 * (q:ℝ)) := by linarith
          positivity)
    intro ψ
    refine le_trans ?_ (joint_bound hg hχ hr hm hn hn4 ψ)
    simp_rw [joint_apply]
    apply le_of_eq
    congr 1
    refine sum_subset (filter_subset _ _) fun p hp hu => ?_
    have hd : ¬ p.Coprime r := fun h => hu (mem_filter.mpr ⟨hp,h⟩)
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p r).mp hd),mul_zero]
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
    · intro p _
      unfold f
      rw [norm_mul,norm_phase,mul_one]
      exact χ.norm_le_one _
    · rw [nsmul_eq_mul,mul_one]
      have hs : m.primesLE.filter (fun p => ¬ p.Coprime r) ⊆ Icc 1 r := by
        intro p hp
        obtain ⟨hp,hd⟩ := mem_filter.mp hp
        have h := (Nat.mem_primesLE.mp hp).2
        rw [h.coprime_iff_not_dvd,not_not] at hd
        exact mem_Icc.mpr ⟨h.one_le,Nat.le_of_dvd (NeZero.pos r) hd⟩
      exact Nat.cast_le.mpr (by simpa using card_le_card hs)

end
end GRHCanon.MV
