import TranscendentalK3AndEtaleBrauerObstructions.TkeSeeds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic.Four
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem promote {a b c d : ℤ_[p]} (e : qA a b c d = 0) (f : qB a b c d = 0)
    (nz : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) : Nonempty (Point ℚ_[p]) := by
  let i := algebraMap ℤ_[p] ℚ_[p]
  refine ⟨⟨i a,i b,i c,i d,?_,?_,?_⟩⟩
  · simpa only [qA,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_pow,map_zero]
      using congrArg i e
  · simpa only [qB,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_pow,map_zero]
      using congrArg i f
  · rintro ⟨ha,hb,hc,hd⟩
    exact nz ⟨PadicInt.ext ha,PadicInt.ext hb,PadicInt.ext hc,PadicInt.ext hd⟩

theorem liftSection (b c d : Polynomial ℤ_[p]) (x : ℤ_[p])
    (e : aeval x (quart b c d) = 0)
    (n : aeval x (derivative (quart b c d)) ≠ 0) :
    Nonempty (Point ℚ_[p]) := by
  let a := numerator b c d
  let t := scale b c d
  apply promote (a := aeval x a) (b := aeval x (b*t)) (c := aeval x (c*t)) (d := aeval x (d*t))
  · rw [← substituteA] at e
    simpa only [a,t,qA,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_pow] using e
  · rw [← substituteB] at e
    simpa only [a,t,qB,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_pow] using e
  · rintro ⟨ha,hb,hc,hd⟩
    apply n
    rw [← substituteA]
    exact zeroDerivative _ _ _ _ _ ha hb hc hd

theorem finiteLift (h : Seed p) : Nonempty (Point ℚ_[p]) := by
  obtain ⟨b,c,d,u,v,w,k,m,e,f,z⟩ := h
  let F := slice (b:ℤ_[p]) c d u v w
  have err : ‖aeval (0:ℤ_[p]) F‖ < ‖aeval (0:ℤ_[p]) (derivative F)‖^2 := by
    have r := normBound e z
    rw [← f] at r
    unfold F
    rw [atZero,atZeroSlope]
    simpa only [quart,slope,db,dc,dd,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_ofNat] using r
  obtain ⟨x,hx,_,val,_⟩ := hensels_lemma err
  have ne : aeval x (derivative F) ≠ 0 := by
    intro he
    rw [← val,he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at err
    exact (norm_nonneg _).not_gt err
  exact liftSection _ _ _ x hx ne

end Bielliptic.Four
end TranscendentalK3AndEtaleBrauerObstructions
