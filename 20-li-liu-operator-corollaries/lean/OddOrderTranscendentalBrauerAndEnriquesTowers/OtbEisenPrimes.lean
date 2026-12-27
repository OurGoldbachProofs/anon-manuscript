import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers

namespace Eisen

variable {p : ℕ} {a : E}

def evalRoot {K : Type*} [Field K] (r : K) (hr : r^2+r+1=0) : E →+* K :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1) (A := K)
    ⟨r, by simp only [neg_smul,one_smul]; linear_combination hr⟩).toRingHom

lemma eval_root {K : Type*} [Field K] (r : K) (hr : r^2+r+1=0) :
    evalRoot r hr w = r := by
  change (0:ℤ) • (1:K) + (1:ℤ) • r = r
  simp

lemma divides_int {z : E} (h : (p:ℤ) ∣ z.re) (g : (p:ℤ) ∣ z.im) : (p:E) ∣ z := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  refine ⟨⟨x,y⟩,?_⟩
  apply QuadraticAlgebra.ext <;> simp [hx,hy]

variable [hp : Fact p.Prime]

lemma norm_mod {z : E} (h : (p:ℤ) ∣ z.norm) :
    (z.re:ZMod p)^2 - (z.re:ZMod p)*z.im + (z.im:ZMod p)^2 = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,norm_eq] at h
  push_cast at h
  exact h

lemma getRoot {z : E} (h : (p:ℤ) ∣ z.norm) (hy : (z.im:ZMod p) ≠ 0) :
    ∃ ρ : E →+* ZMod p, ρ z = 0 := by
  let r := -(z.re:ZMod p)/z.im
  have hr : r^2+r+1=0 := by
    dsimp [r]
    field_simp
    linear_combination norm_mod h
  refine ⟨evalRoot r hr,?_⟩
  conv => lhs; arg 2; rw [asPair z]
  rw [map_add,map_mul,map_intCast,map_intCast,eval_root]
  unfold r
  field_simp
  ring

lemma residue (hn : a.norm = p) :
    ∃ ρ : E →+* ZMod p, ∀ z, ρ z = 0 ↔ a ∣ z := by
  have hp' := (Fact.out : p.Prime)
  have h : (p:ℤ) ∣ a.norm := dvd_of_eq hn.symm
  have hi : (a.im:ZMod p) ≠ 0 := by
    intro he
    have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    have hx : (a.re:ZMod p) = 0 := by simpa [he] using norm_mod h
    obtain ⟨z,hz⟩ := divides_int ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx) hy
    rw [hz,map_mul,QuadraticAlgebra.norm_natCast,sq,mul_assoc] at hn
    have ep : (p:ℤ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    have ee := mul_left_cancel₀ ep (hn.trans (mul_one (p:ℤ)).symm)
    have heq := congrArg Int.natAbs ee
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at heq
    exact hp'.not_dvd_one ⟨_,heq.symm⟩
  obtain ⟨ρ,hρ⟩ := getRoot h hi
  refine ⟨ρ,fun z => ⟨fun hz => ?_,?_⟩⟩
  · have ev (u : E) (hu : ρ u = 0) : (u.re:ZMod p) = -(u.im:ZMod p)*ρ w := by
      conv at hu => lhs; arg 2; rw [asPair u]
      rw [map_add,map_mul,map_intCast,map_intCast] at hu
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left hu
    have hw := congrArg ρ w_sq
    rw [map_add,map_add,map_pow,map_one,map_zero] at hw
    have e : (p:E) ∣ star a * z := by
      apply divides_int <;> rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;>
        simp [ev a hρ,ev z hz] <;> first | ring1 | linear_combination (a.im:ZMod p)*z.im*hw
    obtain ⟨v,hv⟩ := e
    refine ⟨v,mul_left_cancel₀ (show star a ≠ 0 by
      intro he
      have h0 := QuadraticAlgebra.norm_star a
      rw [he,QuadraticAlgebra.norm_zero,hn] at h0
      exact hp'.ne_zero (by exact_mod_cast h0.symm)) ?_⟩
    rw [hv,← mul_assoc, mul_comm (star a),← norm_star_mul,hn,Int.cast_natCast]
  · rintro ⟨u,rfl⟩
    rw [map_mul,hρ,zero_mul]

lemma primeNorm (hn : a.norm = p) : Prime a := by
  obtain ⟨ρ,e⟩ := residue hn
  have ha := (e a).mpr dvd_rfl
  refine ⟨?_,?_,fun x y h => ?_⟩
  · intro h
    rw [h,QuadraticAlgebra.norm_zero] at hn
    exact hp.out.ne_zero (by exact_mod_cast hn.symm)
  · intro h
    exact (h.map ρ).ne_zero ha
  · rw [← e,map_mul,mul_eq_zero,e,e] at h
    exact h

lemma finite_mult {z : E} (hn : a.norm = p) (hz : z ≠ 0) : FiniteMultiplicity a z := by
  refine ⟨size z, fun d => ?_⟩
  have hd := map_dvd QuadraticAlgebra.norm d
  rw [map_pow,hn] at hd
  have he : p^(size z+1) ∣ size z := by simpa [size] using Int.natAbs_dvd_natAbs.mpr hd
  have hle := Nat.le_of_dvd (size_pos hz) he
  have ht := Nat.lt_two_pow_self (n := size z+1)
  exact (ht.trans_le (Nat.pow_le_pow_left hp.out.two_le _)).not_ge (hle.trans (Nat.le_succ _))

end Eisen

end OddOrderTranscendentalBrauerAndEnriquesTowers
