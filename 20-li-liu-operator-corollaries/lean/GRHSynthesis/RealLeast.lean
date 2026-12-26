module

/- Adapted from GRHCanon.QuadraticLeast and GRHApex.Ankeny (Apache-2.0). -/
public import GRHSynthesis.RealZeta
public import GRHCanon.QuadraticSplitting

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications.Smooth GRHApex GRHDeep Real Finset
open GRHCanon.Splitting (remove_powers values)
open scoped Classical

namespace RQ
variable {q : ℕ} {X : ℝ}

theorem scale (hq : 2 ≤ q) :
    8 ≤ ((6 * 10^15) * log (3 * (q:ℝ)))^2 ∧
    (6 * 10^15) * L q = √(((6 * 10^15) * log (3 * (q:ℝ)))^2) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h := one_le_log (show (4:ℝ) ≤ 3 * (q:ℝ) by linarith)
  constructor
  · exact le_trans (by norm_num : (8:ℝ) ≤ ((6 * 10^15) * 1)^2) (by gcongr)
  · rw [Real.sqrt_sq (by positivity),L]

def primeRamp (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊2*X⌋₊, twist χ p * ramp X X p

/-- The prime-only ramp retains its main term, even for a large modulus. -/
theorem prime_ramp [NeZero q] (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hx : 8 ≤ X) (hq : X ≤ q) :
    ‖primeRamp χ X - (if χ = 1 then (1:ℂ) else 0) * ((X + X/2 : ℝ) : ℂ)‖ ≤
      41 * 10^14 * √X * L q := by
  have h0 : 0 < X := by linarith
  have he : (∑' n, twist χ n * ramp X X n) =
      ∑ n ∈ Icc 1 ⌊2*X⌋₊, twist χ n * ramp X X n := by
    refine tsum_eq_sum fun n hn => ?_
    by_cases h : n = 0
    · simp [h,twist]
    have ht : 2*X < (n:ℝ) := (Nat.floor_lt (by positivity)).mp
      (lt_of_not_ge fun e => hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,e⟩))
    rw [ramp_zero ht.le h0.le,mul_zero]
  have hu := Ankeny.smoothed hg χ hx hq le_rfl
  rw [he] at hu
  have hr := remove_powers χ (x := 2*X) (by linarith)
    (fun n => ramp X X n) (fun n => ramp_norm X n h0)
  rw [norm_sub_rev] at hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hr hu).trans ?_)
  have hl : 0 ≤ log (2*X) := log_nonneg (by linarith)
  have ht : log (2*X) ≤ L q := log_le_log (by linarith) (by linarith)
  have hs : √(2*X) ≤ 2 * √X := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)
  have hf : 2 * √(2*X) * log (2*X) ≤ 2 * (2 * √X) * L q := by gcongr
  linarith only [hf,mul_nonneg (sqrt_nonneg X) (hl.trans ht)]

theorem positive_value [NeZero q] (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol ((q:ℤ)) p : ℂ))
    (hx : 8 ≤ X) (hq : X ≤ q) (hs : (6 * 10^15) * L q ≤ √X) :
    ∃ p : ℕ, p.Prime ∧ primeSymbol ((q:ℤ)) p = 1 ∧ (p:ℝ) ≤ 2*X := by
  by_contra! h
  have he : primeRamp χ X = -primeRamp (1 : DirichletCharacter ℂ q) X := by
    rw [primeRamp,primeRamp,← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hb,ht⟩ := Nat.mem_primesLE.mp hp
    have hh := (Nat.cast_le.mpr hb).trans (Nat.floor_le (show 0 ≤ 2*X by linarith))
    unfold twist
    by_cases hu : IsUnit (p : ZMod q)
    · rw [MulChar.one_apply hu]
      have hn := MulChar.apply_ne_zero_iff (χ := χ) |>.mpr hu
      rw [hc p ht] at hn ⊢
      rcases values ((q:ℤ)) p with h0|h1|hm
      · exact (hn (by simp [h0])).elim
      · exact ((h p ht h1).not_ge hh).elim
      · simp [hm]
    rw [MulChar.map_nonunit _ hu,MulChar.map_nonunit _ hu]
    simp
  have hi := prime_ramp hg χ hx hq
  have hj := prime_ramp hg (1 : DirichletCharacter ℂ q) hx hq
  rw [ite_eq_right hχ,zero_mul,sub_zero,he,norm_neg] at hi
  rw [ite_eq_left rfl,one_mul,norm_sub_rev] at hj
  have hk := (norm_le_norm_sub_add _ _).trans (add_le_add hj hi)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)] at hk
  have hl := mul_le_mul_of_nonneg_right hs (sqrt_nonneg X)
  rw [mul_self_sqrt (by linarith)] at hl
  linarith only [hx,hk,hl]

/-- For small discriminants use an odd prime factor of d−1 or d−4.
For d = 5 use 11, since 4² is 5 modulo 11. -/
theorem small_split (hq : 2 ≤ q) (hd : Int.IsFundamentalDiscr (q:ℤ)) :
    ∃ p : ℕ, p.Prime ∧ primeSymbol (q:ℤ) p = 1 ∧ p ≤ q+6 := by
  have hm := hd.emod_four_eq_zero_or_one
  have hn : q ≠ 4 := by
    rintro rfl
    exact nonsquare hd hq ⟨2,rfl⟩
  by_cases h5 : q = 5
  · subst q
    exact ⟨11,by decide,by decide +kernel,by decide⟩
  obtain ⟨a,ha,hb,ho,hl⟩ : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 2 ∧ ¬ 2 ∣ q - a*a ∧ a*a+2 ≤ q := by
    by_cases h : 2 ∣ q
    · exact ⟨1,le_rfl,by decide,by omega,by omega⟩
    · exact ⟨2,by decide,le_rfl,by omega,by omega⟩
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show q - a*a ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hn2 : p ≠ 2 := by rintro rfl; exact ho hp'
  have hu : (a : ZMod p) ≠ 0 := fun h =>
    (show a < p by have := hp.two_le; omega).not_ge
      (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp h))
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hp'
  rw [Nat.cast_sub (by omega),Nat.cast_mul,sub_eq_zero] at hz
  have he : ((q:ℤ) : ZMod p) = (a:ZMod p) * a := by rw [Int.cast_natCast,hz]
  have hle := Nat.le_of_dvd (show 0 < q-a*a by omega) hp'
  refine ⟨p,hp,?_,by omega⟩
  rw [primeSymbol,ite_eq_right hn2,← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff p (he.trans_ne (mul_ne_zero hu hu))).mpr ⟨_,he⟩

theorem split_symbol [NeZero q] (hg : PrimitiveGRH) (hq : 2 ≤ q) (hd : Int.IsFundamentalDiscr (q:ℤ))
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol ((q:ℤ)) p : ℂ)) :
    ∃ p : ℕ, p.Prime ∧ primeSymbol ((q:ℤ)) p = 1 ∧
      (p:ℝ) ≤ 72 * 10^30 * log (3 * (q:ℝ))^2 := by
  obtain ⟨hx,hs⟩ := scale hq
  let X := ((6 * 10^15) * log (3 * (q:ℝ)))^2
  rw [show 72 * 10^30 * log (3 * (q:ℝ))^2 = 2 * X by unfold X; ring]
  rcases le_total X (q:ℝ) with h|h
  · exact positive_value hg χ hχ hc hx h hs.le
  obtain ⟨p,hp,he,hb⟩ := small_split hq hd
  have ht : (p:ℝ) ≤ (q:ℝ) + 6 := by exact_mod_cast hb
  exact ⟨p,hp,he,by change 8 ≤ X at hx; linarith only [ht,h,hx]⟩

variable {Y : ℝ}

theorem separate [NeZero q] (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hX : 8 ≤ X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y)
    (hlarge : (6 * 10^15) * L Y ≤ Real.sqrt X) :
    ∃ p : ℕ, p.Prime ∧ χ p ≠ 0 ∧ χ p ≠ 1 ∧ (p:ℝ) ≤ 2 * X := by
  by_contra! h
  have ht := Ankeny.agree χ (X := X) (by linarith)
    (fun p hp hb hu => by_contra fun hn => (h p hp hu hn).not_ge hb)
  have hi := Ankeny.smoothed hg χ hX hY hq
  have hj := Ankeny.smoothed hg (1 : DirichletCharacter ℂ q) hX hY hq
  rw [ite_eq_right hχ, zero_mul, sub_zero, ht] at hi
  rw [ite_eq_left rfl, one_mul, norm_sub_rev] at hj
  have hk := (norm_le_norm_sub_add _ _).trans (add_le_add hj hi)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hk
  have hl := mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg X)
  rw [Real.mul_self_sqrt (by linarith)] at hl
  linarith only [hX, hk, hl]

/-- Use the modulus as the outer contour scale. When it is too small,
the minimum is no larger than its own reduced residue. -/
theorem ankeny_sharper (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ IsLeast {n : ℕ | χ n ≠ 0 ∧ χ n ≠ 1} p ∧
      (p:ℝ) ≤ 72 * 10^30 * log (3 * (q:ℝ))^2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨p,hp,hmin,_⟩ := ankeny_least hg q hq χ hχ
  refine ⟨p,hp,hmin,?_⟩
  obtain ⟨hx,hs⟩ := scale hq
  let X := ((6 * 10^15) * log (3 * (q:ℝ)))^2
  rw [show 72 * 10^30 * log (3 * (q:ℝ))^2 = 2 * X by unfold X; ring]
  rcases le_total X (q:ℝ) with h|h
  · obtain ⟨r,_,hn,he,hb⟩ := separate hg χ hχ hx h le_rfl hs.le
    exact (Nat.cast_le.mpr (hmin.2 (show r ∈ {n : ℕ | χ n ≠ 0 ∧ χ n ≠ 1} from
      ⟨hn,he⟩))).trans hb
  have hm : p ≤ (p : ZMod q).val := by
    apply hmin.2
    simp only [Set.mem_ofPred_eq,ZMod.natCast_zmod_val]
    exact hmin.1
  have ht := Nat.cast_le.mpr (hm.trans (ZMod.val_lt _).le) |>.trans h
  exact ht.trans (by have h0 : 0 ≤ X := sq_nonneg _; linarith)

open NumberField



variable (K : Type*) [Field K] [NumberField K] {d : ℕ} [NeZero d]

theorem least (hf : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d) (hg : PrimitiveGRH) (h : Module.finrank ℚ K = 2) (hd : discr K = (d:ℤ))
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol ((d:ℤ)) p : ℂ)) :
    ∃ p : ℕ, IsLeast {r : ℕ | r.Prime ∧ (IQ.ideals K r).ncard = 2} p ∧
      p.Coprime d ∧ (p:ℝ) ≤ 72 * 10^30 * log (3 * (d:ℝ))^2 := by
  obtain ⟨r,hr,he,hb⟩ := split_symbol hg hn hf χ hχ hc
  have hi (p : ℕ) (hp : p.Prime) : ((IQ.ideals K p).ncard : ℂ) = 1 + χ p := by
    rw [hc p hp,← hd]
    exact prime_ideal_count K h p hp
  let S := {p : ℕ | p.Prime ∧ (IQ.ideals K p).ncard = 2}
  have hm : r ∈ S := by
    refine ⟨hr,?_⟩
    have hz := hi r hr
    rw [hc r hr,he,Int.cast_one,one_add_one_eq_two] at hz
    exact_mod_cast hz
  let p := sInf S
  have hp : p ∈ S := Nat.sInf_mem ⟨r,hm⟩
  refine ⟨p,⟨hp,fun _ hn => Nat.sInf_le hn⟩,?_,(Nat.cast_le.mpr (Nat.sInf_le hm)).trans hb⟩
  apply (ZMod.isUnit_iff_coprime p d).mp
  apply (MulChar.apply_ne_zero_iff (χ := χ)).mp
  intro hz
  have hu := hi p hp.1
  rw [hp.2,hz] at hu
  norm_num at hu


end RQ

open NumberField

/-- The least rational prime with two ideals of norm p, including p = 2
whenever it splits. The bound covers all positive, nontrivial fundamental discriminants. -/
theorem least_split_prime (hg : PrimitiveGRH) (d : ℕ) [NeZero d]
    (hd : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d) :
    ∃ p : ℕ, IsLeast {r : ℕ | r.Prime ∧ (IQ.ideals (RealField d hd hn) r).ncard = 2} p ∧
      p.Coprime d ∧ (p:ℝ) ≤ 72 * 10^30 * log (3 * (d:ℝ))^2 := by
  obtain ⟨χ,hχ,hc,_,_⟩ := fundamental_zeta d hd hn
  exact RQ.least _ hd hn hg (real_degree d hd hn) (real_discriminant d hd hn) χ hχ hc

theorem inert_iff (K : Type*) [Field K] [NumberField K] (h : Module.finrank ℚ K = 2)
    {d : ℕ} (hd : discr K = (d:ℤ)) {χ : DirichletCharacter ℂ d}
    (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol ((d:ℤ)) p : ℂ))
    (p : ℕ) (hp : p.Prime) :
    (IQ.ideals K p).ncard = 0 ↔ χ p ≠ 0 ∧ χ p ≠ 1 := by
  have hi : ((IQ.ideals K p).ncard : ℂ) = 1 + χ p := by
    rw [hc p hp,← hd]
    exact prime_ideal_count K h p hp
  rw [← Nat.cast_eq_zero (R := ℂ),hi,hc p hp]
  rcases values ((d:ℤ)) p with he|he|he <;> norm_num [he]


theorem least_inert_prime (hg : PrimitiveGRH) (d : ℕ) [NeZero d]
    (hd : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d) :
    ∃ p : ℕ, IsLeast {r : ℕ | r.Prime ∧ (IQ.ideals (RealField d hd hn) r).ncard = 0} p ∧
      p.Coprime d ∧ (p:ℝ) ≤ 72 * 10^30 * log (3 * (d:ℝ))^2 := by
  obtain ⟨χ,hχ,hc,_,_⟩ := fundamental_zeta d hd hn
  obtain ⟨p,hp,hm,hb⟩ := RQ.ankeny_sharper hg _ hn χ hχ
  have hi := inert_iff _ (real_degree d hd hn) (real_discriminant d hd hn) hc
  refine ⟨p,⟨⟨hp,(hi p hp).mpr hm.1⟩,?_⟩,
    (ZMod.isUnit_iff_coprime _ _).mp (MulChar.apply_ne_zero_iff.mp hm.1.1),hb⟩
  exact fun r hr => hm.2 ((hi r hr.1).mp hr.2)

end
end GRHSynthesis
