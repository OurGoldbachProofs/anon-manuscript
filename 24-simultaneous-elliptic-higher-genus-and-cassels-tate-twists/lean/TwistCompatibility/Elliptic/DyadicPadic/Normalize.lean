import TwistCompatibility.Elliptic.DyadicPadic.Table

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (Distinct angular)

variable {h k z : ℚ_[2]} {a b c : Cl2}

theorem square_scale (hz : z ≠ 0) (m : Hit h k a b c) :
    Hit (z^2*h) (z^2*k) a b c := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,ht,ha,hb,hc⟩
  · exact zero_hit _ _
  have hs {w : ℚ_[2]} (hw : w ≠ 0) : cl2 (z^2*w) = cl2 w := by
    rw [cl_mul (pow_ne_zero 2 hz) hw,cl_square (pow_ne_zero 2 hz) (IsSquare.sq _),zero_add]
  refine Or.inr ⟨z^2*x,ht,?_,?_,?_⟩
  · intro hn
    rw [hs (right_ne_zero_of_mul hn)]
    exact ha (right_ne_zero_of_mul hn)
  · intro hn
    have hn' := mt (congrArg (z^2 * ·)) hn
    rw [← mul_sub,hs (sub_ne_zero.mpr hn')]
    exact hb hn'
  · intro hn
    have hn' := mt (congrArg (z^2 * ·)) hn
    rw [← mul_sub,hs (sub_ne_zero.mpr hn')]
    exact hc hn'

theorem scale_iff (hz : z ≠ 0) : Hit h k a b c ↔ Hit (z^2*h) (z^2*k) a b c := by
  refine ⟨square_scale hz,fun m => ?_⟩
  have ht := square_scale (inv_ne_zero hz) m
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz),inv_mul_cancel_left₀ (pow_ne_zero _ hz)] at ht

theorem swap_iff : Hit h k a b c ↔ Hit k h a c b := ⟨swap_hit,swap_hit⟩

theorem shift_iff : Hit h k a b c ↔ Hit (-h) (k-h) b a c := by
  refine ⟨fun m => ?_,shift_hit⟩
  exact shift_hit (by rwa [neg_neg,sub_neg_eq_add,sub_add_cancel] )

theorem equal_depth (s : Distinct h k) (he : h.valuation = k.valuation) :
    (-h).valuation < (k-h).valuation := by
  have hn : ‖k/h‖ = 1 := by
    rw [norm_div,Padic.norm_eq_zpow_neg_valuation s.right,
      Padic.norm_eq_zpow_neg_valuation s.left,he,div_self (by positivity)]
  have hz : 1-k/h ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq s.left).mp s.apart.symm))
  obtain ⟨n,hp,hv⟩ := small_exp hz (units_close hn)
  rw [show k-h = -h*(1-k/h) by field_simp [s.left]; ring,
    Padic.valuation_mul (neg_ne_zero.mpr s.left) hz,hv]
  omega

theorem shifted_distinct (s : Distinct h k) : Distinct (k-h) (-h) := by
  refine ⟨sub_ne_zero.mpr s.apart.symm,neg_ne_zero.mpr s.left,?_⟩
  intro he
  exact s.right (by linear_combination he)

theorem rescale_exp (x : ℚ_[2]) (n : ℤ) (m : ℕ) (he : n+n+x.valuation = m) :
    ((2:ℚ_[2])^n)^2*x = 2^m*(angular x : ℚ_[2]) := by
  rw [sq,← zpow_add₀ two_ne,← zpow_natCast,← he,zpow_add₀ two_ne (n+n) x.valuation,
    mul_assoc,factor]

/-- Square scaling removes an arbitrary common even power, also for
negative valuations. A residue is its own inverse modulo eight. -/
theorem normalize (s : Distinct h k) (he : k.valuation < h.valuation) :
    ∃ (z : ℚ_[2]) (v : Fin 2) (t : ℕ) (u d : ℤ),
      z ≠ 0 ∧ 0 < t ∧ Odd u ∧ Rep (v.val+t) (z^2*h) (u*d) ∧ Rep v.val (z^2*k) d := by
  let n := -(k.valuation/2)
  let v : Fin 2 := ⟨(k.valuation%2).toNat,by omega⟩
  let t := (h.valuation-k.valuation).toNat
  let a := (red (angular h)).val
  let b := (red (angular k)).val
  have ha : Odd (a : ℤ) := Int.odd_iff.mpr (by exact_mod_cast angular_odd s.left)
  have hb : Odd (b : ℤ) := Int.odd_iff.mpr (by exact_mod_cast angular_odd s.right)
  refine ⟨(2:ℚ_[2])^n,v,t,(a:ℤ)*b,b,zpow_ne_zero _ two_ne,by unfold t; omega,
    ha.mul hb,⟨(ha.mul hb).mul hb,angular h,?_,rescale_exp h n _ ?_⟩,
    ⟨hb,angular k,?_,rescale_exp k n _ ?_⟩⟩
  · have hsq := (by decide +kernel : ∀ w : ZMod 8, w.val%2 = 1 → w*w = 1) _ (angular_odd s.right)
    simp only [a,b,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_assoc,hsq,mul_one]
  · dsimp only [v,n,t]
    omega
  · simp only [b,Int.cast_natCast,ZMod.natCast_zmod_val]
  · dsimp only [v,n]
    omega

end TwistCompatibility.Elliptic.DyadicPadic
