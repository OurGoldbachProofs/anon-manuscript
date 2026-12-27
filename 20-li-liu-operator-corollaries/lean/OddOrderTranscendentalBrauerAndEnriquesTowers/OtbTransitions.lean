import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbNormAtlas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Kummer

open Cyclic
variable {K : Type*} [Field K]

theorem reverseWord {c t : K} (nc : c ≠ 0) (nt : t ≠ 0) :
    sym (-c/t) t⁻¹= -sym c t := by
  have n := div_ne_zero (neg_ne_zero.mpr nc) nt
  have inv : sym (-c/t) t⁻¹= -sym (-c/t) t := by
    rw [← add_eq_zero_iff_eq_neg,← Cyclic.mul n (inv_ne_zero nt) nt,inv_mul_cancel₀ nt]
    exact kill n one_ne_zero 1 0 0 (by simp [Cyclic.norm])
  rw [inv,Cyclic.flip n nt,Cyclic.div nt (neg_ne_zero.mpr nc) nt,diagonal nt,sub_zero,neg_neg,
    show -c=c*(-1)^3 by ring,rescale nt nc (by simp),Cyclic.flip nt nc]

theorem reverseAtlas {F G : K} (p : Slot F) (q : Slot G) {r a b d l : K}
    (nr : r ≠ 0) (g : G=r^2*F) (h : Atlas p q r a b) (j : Atlas q p r⁻¹ d l)
    (t : ratio p q r ≠ 0) (c : cut p q r ≠ 0) : sym d l= -sym a b := by
  have gh : F=r⁻¹^2*G := by rw [g]; field_simp
  obtain ⟨u,v⟩ := reverseSlope p q r nr
  rw [agree p q r g h t c,agree q p r⁻¹ gh j (u.trans_ne (inv_ne_zero t))
    (v.trans_ne (div_ne_zero (neg_ne_zero.mpr c) t)),u,v,reverseWord c t]

theorem overlap {F G : K} (p : Slot F) (q : Slot G) {r a b y : K}
    (e : y^2=F) (g : G=r^2*F) (h : Atlas p q r a b)
    (t : ratio p q r ≠ 0) (c : cut p q r ≠ 0) (u : p.U ≠ 0) (v : q.U ≠ 0)
    {f f' k k' m m' n n' : K} (hf : f ≠ 0) (hf' : f' ≠ 0) (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hm : m ≠ 0) (hm' : m' ≠ 0) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (l : p.A+p.B*y=f*m^3) (l' : p.A-p.B*y=f'*m'^3)
    (z : q.A+q.B*(r*y)=k*n^3) (z' : q.A-q.B*(r*y)=k'*n'^3) :
    sym a b=sym f k+sym f' k' := by
  rw [pulled p q r y e g h t c u v,l,l',z,z',changeBoth hf hk hm hn,
    changeBoth hf' hk' hm' hn']

end Kummer
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
