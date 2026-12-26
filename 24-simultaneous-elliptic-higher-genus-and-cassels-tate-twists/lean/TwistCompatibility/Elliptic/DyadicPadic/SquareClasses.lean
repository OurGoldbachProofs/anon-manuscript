import TwistCompatibility.Elliptic.Padic.SquareClasses

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic

open TwistCompatibility.Elliptic.Odd (angular angular_nonzero angular_mul unit_norm norm_one_val)

local notation "F" => ZMod 2

/-- Valuation parity, then the two nonconstant binary digits of the odd part. -/
abbrev Cl2 := F × F × F

def red : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3

def bits (a : ZMod 8) : F × F := (↑(a.val/2), ↑(a.val/4))

def cl2 (x : ℚ_[2]) : Cl2 := (x.valuation, bits (red (angular x)))

def code (a : Cl2) : ℕ := 4*a.1.val + (a.2.1.val + 2*a.2.2.val)

theorem code_inj : Function.Injective code := by
  unfold Function.Injective
  decide +kernel

theorem code_zero : code 0 = 0 := rfl

theorem code_add (a b : Cl2) : code (a+b) = code a ^^^ code b := by
  revert a b
  decide +kernel

theorem two_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num

theorem angular_odd {x : ℚ_[2]} (hx : x ≠ 0) : (red (angular x)).val % 2 = 1 := by
  have hu : IsUnit (angular x) := PadicInt.isUnit_iff.mpr (unit_norm (angular_nonzero hx))
  obtain ⟨v,hv⟩ := isUnit_iff_dvd_one.mp (hu.map red)
  exact (by decide +kernel : ∀ a b : ZMod 8, 1 = a*b → a.val%2 = 1) _ _ hv

theorem bits_mul {a b : ZMod 8} (ha : a.val%2 = 1) (hb : b.val%2 = 1) :
    bits (a*b) = bits a + bits b := by
  revert a b
  decide +kernel

theorem cl_mul {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    cl2 (x*y) = cl2 x + cl2 y := by
  simp only [cl2,Padic.valuation_mul hx hy,Int.cast_add,angular_mul hx hy,map_mul,
    bits_mul (angular_odd hx) (angular_odd hy),Prod.mk_add_mk]

theorem twice (u : Cl2) : u + u = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

theorem cl_square {x : ℚ_[2]} (hx : x ≠ 0) (hs : IsSquare x) : cl2 x = 0 := by
  obtain ⟨z,rfl⟩ := hs
  have hz := left_ne_zero_of_mul hx
  rw [cl_mul hz hz,twice]

theorem lift_eight (a : ℤ_[2]) (ha : red a = 1) : IsSquare (a : ℚ_[2]) := by
  have hd : ((2:ℤ_[2])^3) ∣ (1^2 - a) := by
    change ((↑(2:ℕ):ℤ_[2])^3) ∣ (1^2 - a)
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker]
    change red (1^2 - a) = 0
    rw [one_pow,map_sub,map_one,ha,sub_self]
  obtain ⟨w,hw⟩ := hd
  obtain ⟨z,hz⟩ := Mixed.lift_square (a := a) (b := (1 : ℤ_[2])) (by
    rw [hw,norm_mul,norm_pow,mul_one]
    have h2 : ‖(2:ℤ_[2])‖ = (2:ℝ)⁻¹ := by
      simpa only [Nat.cast_ofNat] using (PadicInt.norm_p (p := 2))
    rw [h2]
    linarith [PadicInt.norm_le_one w])
  exact (isSquare_iff_exists_sq _).mpr ⟨z,hz.symm⟩

theorem square_iff {x : ℚ_[2]} (hx : x ≠ 0) : IsSquare x ↔ cl2 x = 0 := by
  refine ⟨cl_square hx,fun hc => ?_⟩
  have hv : (x.valuation : F) = 0 := congrArg Prod.fst hc
  have hu : bits (red (angular x)) = 0 := congrArg Prod.snd hc
  have ht := (by decide +kernel : ∀ a : ZMod 8, a.val%2 = 1 → bits a = 0 → a = 1)
    _ (angular_odd hx) hu
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.valuation 2).mp hv
  obtain ⟨a,ha⟩ := lift_eight (angular x) ht
  change x / (2 : ℚ_[2]) ^ x.valuation = a * a at ha
  rw [div_eq_iff (zpow_ne_zero _ two_ne)] at ha
  refine ⟨a * (2 : ℚ_[2]) ^ m,?_⟩
  rw [ha,hm,show ((2:ℕ) : ℤ) * m = m+m by ring,zpow_add₀ two_ne]
  ring

theorem red_odd {a : ℤ_[2]} (ha : (red a).val%2 = 1) : PadicInt.toZMod a ≠ 0 := by
  intro he
  rw [Mixed.Isogeny.small_iff,PadicInt.norm_lt_one_iff_dvd] at he
  obtain ⟨b,rfl⟩ := he
  rw [map_mul,map_natCast] at ha
  exact (by decide +kernel : ∀ x : ZMod 8, ((↑(2:ℕ):ZMod 8)*x).val%2 ≠ 1) _ ha

theorem cl_unit {a : ℤ_[2]} (ha : (red a).val%2 = 1) :
    cl2 (a : ℚ_[2]) = (0,bits (red a)) := by
  have hv := norm_one_val (unit_norm (red_odd ha))
  have h : angular (a : ℚ_[2]) = a := by
    apply Subtype.ext
    change (a : ℚ_[2]) / (2 : ℚ_[2]) ^ (a : ℚ_[2]).valuation = a
    rw [hv,zpow_zero,div_one]
  rw [cl2,hv,h,Int.cast_zero]

theorem mn : cl2 (-1 : ℚ_[2]) = (0,1,1) := by
  have hu := cl_unit (a := (-1 : ℤ_[2])) (by rw [map_neg,map_one]; decide)
  rw [PadicInt.coe_neg,PadicInt.coe_one,map_neg,map_one] at hu
  exact hu

theorem same_class {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    cl2 x = cl2 y ↔ ∃ u : ℚ_[2], u ≠ 0 ∧ x = y*u^2 := by
  constructor
  · intro he
    have hs := (square_iff (mul_ne_zero hx hy)).mpr (by rw [cl_mul hx hy,he,twice])
    obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp hs
    have hn : w ≠ 0 := fun h => mul_ne_zero hx hy (by rw [hw,h]; simp)
    refine ⟨w/y,div_ne_zero hn hy,?_⟩
    field_simp
    exact hw
  rintro ⟨u,hu,rfl⟩
  rw [cl_mul hy (pow_ne_zero 2 hu),cl_square (pow_ne_zero 2 hu) (IsSquare.sq _),add_zero]

end TwistCompatibility.Elliptic.DyadicPadic
