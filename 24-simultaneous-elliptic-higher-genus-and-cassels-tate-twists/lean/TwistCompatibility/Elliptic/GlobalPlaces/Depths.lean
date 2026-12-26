import TwistCompatibility.Elliptic.GlobalPlaces.Unified

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open Normalized (charUnit)

def depth (p : ℕ) (a : ℤ) := a.natAbs.factorization p

variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem valuation (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (a : ℚ_[p]).valuation = depth p a := by
  rw [Padic.valuation_intCast,padicValInt,depth,Nat.factorization_def _ (Fact.out : p.Prime)]

theorem norm_formula (p : ℕ) [Fact p.Prime] (ha : a ≠ 0) :
    ‖(a : ℚ_[p])‖ = (p : ℝ)^(-(depth p a : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr ha),valuation]

theorem less (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(a : ℚ_[p])‖ < ‖(b : ℚ_[p])‖ ↔ depth p b < depth p a := by
  rw [norm_formula p ha,norm_formula p hb,zpow_lt_zpow_iff_right₀
    (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt),neg_lt_neg_iff,Nat.cast_lt]

theorem farther (ha : a ≠ 0) (hb : b ≠ 0) (he : depth p b < depth p a) :
    depth p (a-b) = depth p b := by
  have h := (less ha hb).mpr he
  have hn := Odd.norm_dom h
  rw [norm_sub_rev,← Int.cast_sub,norm_formula p (sub_ne_zero.mpr
    (fun e => he.ne (by rw [e]))),norm_formula p hb,
    (zpow_right_strictMono₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt :
      (1:ℝ) < p)).injective.eq_iff,neg_inj,Nat.cast_inj] at hn
  exact hn

theorem nearer (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (he : depth p b = depth p a) :
    depth p a ≤ depth p (a-b) := by
  have h := Odd.norm_sub_le (a : ℚ_[p]) (b : ℚ_[p])
  rw [← Int.cast_sub,norm_formula p (sub_ne_zero.mpr hab),norm_formula p ha,norm_formula p hb,
    he,max_self,zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt),
    neg_le_neg_iff,Nat.cast_le] at h
  exact h

theorem integral_class (p : ℕ) [Fact p.Prime] (ha : a ≠ 0) :
    Odd.cl (a : ℚ_[p]) = ((depth p a : F),charUnit p a) := by
  let u := a/(p:ℤ)^depth p a
  have hd : ((p:ℤ)^depth p a) ∣ a := by
    rw [← Nat.cast_pow,Int.natCast_dvd]
    exact Nat.ordProj_dvd _ _
  have ht : (p:ℤ)^depth p a * u = a := Int.mul_ediv_cancel' hd
  have hu : (u : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨t,he⟩
    apply Nat.pow_succ_factorization_not_dvd (by omega : a.natAbs ≠ 0) (Fact.out : p.Prime)
    rw [← Int.natCast_dvd,Nat.cast_pow,pow_succ]
    exact ⟨t,by rw [mul_assoc,← he]; exact ht.symm⟩
  have he : Odd.angular (a : ℚ_[p]) = (u : ℤ_[p]) := by
    apply Subtype.ext
    change (a : ℚ_[p])/(p:ℚ_[p])^(a : ℚ_[p]).valuation = ((u : ℤ_[p]) : ℚ_[p])
    rw [valuation,zpow_natCast,PadicInt.coe_intCast,div_eq_iff (pow_ne_zero _ Odd.prime_ne),mul_comm]
    exact_mod_cast ht.symm
  have hh := cl_unit_int hu
  have hv := Odd.cl_unit (x := (u : ℤ_[p])) (by rwa [map_intCast])
  rw [PadicInt.coe_intCast,map_intCast,hh] at hv
  rw [Odd.cl,valuation,he,map_intCast,Int.cast_natCast,← (Prod.mk.inj hv).2]
  rfl

structure Depths (p : ℕ) (n r : ℕ) (a b : ℤ) : Prop extends Distinct a b where
  first : depth p a = n+r
  second : depth p b = r
  diff : depth p (a-b) = r

variable (E : Normalized.Curve)

theorem adjacent (p : ℕ) [Fact p.Prime] :
    Depths p (E.n p) (min (E.depth p) (E.other p)) (E.positions p).2.1 (E.positions p).2.2 := by
  have ha : (E.H : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr E.Hpos
  have hb : (E.K : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr E.Kpos
  have hd : (E.H : ℤ) ≠ E.K := fun e => E.distinct (Int.ofNat_injective e)
  have h₁ : depth p E.H = E.depth p := rfl
  have h₂ : depth p E.K = E.other p := rfl
  have h₃ : depth p ((E.H:ℤ)-E.K) = E.gap p := rfl
  have h₄ : depth p ((E.K:ℤ)-E.H) = E.gap p := by
    rw [← h₃,show (E.K:ℤ)-E.H = -((E.H:ℤ)-E.K) by ring,depth,depth,Int.natAbs_neg]
  unfold Normalized.Curve.positions
  split
  · rename_i h
    have hg := farther ha hb (p := p) (by omega)
    dsimp only
    exact ⟨⟨ha,hb,hd⟩,by unfold Normalized.Curve.n; omega,by omega,by omega⟩
  split
  · rename_i h
    have hg := farther hb ha (p := p) (by omega)
    dsimp only
    exact ⟨⟨hb,ha,hd.symm⟩,by unfold Normalized.Curve.n; omega,by omega,by omega⟩
  have hg := nearer ha hb hd (p := p) (by omega)
  have hn : (E.K:ℤ)-E.H ≠ -(E.H:ℤ) := by omega
  dsimp only
  refine ⟨⟨sub_ne_zero.mpr hd.symm,neg_ne_zero.mpr ha,hn⟩,
    by unfold Normalized.Curve.n; omega,?_,?_⟩
  · rw [depth,Int.natAbs_neg]
    change E.depth p = _
    omega
  rw [sub_neg_eq_add,sub_add_cancel,h₂]
  omega

theorem common_one (h : p ∣ E.H ∧ p ∣ E.K) : min (E.depth p) (E.other p) = 1 := by
  have hp := (Fact.out : p.Prime)
  have ht := (Nat.squarefree_iff_factorization_le_one
    (Nat.gcd_ne_zero_left E.Hpos)).mp E.primitive p
  rw [Nat.factorization_gcd E.Hpos E.Kpos,Finsupp.inf_apply] at ht
  have hu := hp.factorization_pos_of_dvd E.Hpos h.1
  have hv := hp.factorization_pos_of_dvd E.Kpos h.2
  unfold Normalized.Curve.depth Normalized.Curve.other
  omega

theorem single_pair (hm : p ∈ E.places) (h : ¬(p ∣ E.H ∧ p ∣ E.K)) :
    min (E.depth p) (E.other p) = 0 ∧ 0 < E.n p := by
  have hz : min (E.depth p) (E.other p) = 0 := by
    rcases not_and_or.mp h with a|a
    · simp [Normalized.Curve.depth,Nat.factorization_eq_zero_of_not_dvd a]
    simp [Normalized.Curve.other,Nat.factorization_eq_zero_of_not_dvd a]
  refine ⟨hz,?_⟩
  rw [Normalized.Curve.n,hz,Nat.sub_zero]
  have hp := (Fact.out : p.Prime)
  simp only [Normalized.Curve.places,Finset.mem_erase,Finset.mem_union,Nat.mem_primeFactors] at hm
  unfold Normalized.Curve.depth Normalized.Curve.other Normalized.Curve.gap
  rcases hm.2 with (a|a)|a <;> have := hp.factorization_pos_of_dvd a.2.2 a.2.1 <;> omega

end TwistCompatibility.Elliptic.GlobalPlaces.Sources
