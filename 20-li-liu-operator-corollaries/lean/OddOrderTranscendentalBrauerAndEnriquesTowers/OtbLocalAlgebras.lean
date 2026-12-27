import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbAzumaya
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbTransitions
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSevenJump

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Kummer

variable {K : Type*} [Field K] [CharZero K]

def omega (e : K) := (-1-e)/2

theorem primitive {e : K} (h : e^2= -3) : omega e^2+omega e+1=0 ∧
    omega e*omega (-e)=1 ∧ omega e ≠ 1 := by
  unfold omega
  refine ⟨?_,?_,?_⟩
  · linear_combination h/4
  · linear_combination -h/4
  · intro t
    have k : e= -3 := by linear_combination -2*t
    rw [k] at h
    norm_num at h

theorem overPoint {e : K} (he : e^2= -3) (b i j : Bool) (x u r : K)
    (hx : i=true → x=0) (hu : j=true → u=0) :
    ∃ (p : Slot (branch b i x)) (q : Slot (branch (!b) j u)) (a c : K),
      Presented e b i x p ∧ Presented e (!b) j u q ∧ Atlas p q r a c ∧
      IsAzumaya K (Cyclic.algebra (omega e) a c) ∧
      Module.finrank K (Cyclic.algebra (omega e) a c)=9 := by
  obtain ⟨p,q,a,c,m,n,k⟩ := atlas r he b i j x u hx hu
  exact ⟨p,q,a,c,m,n,k,Cyclic.azumaya (primitive he).1 (by simp)
    (isUnit_iff_ne_zero.mpr k.1) (isUnit_iff_ne_zero.mpr k.2.1)⟩

open Seven
abbrev LocalAlg (e z : Z) := Cyclic.algebra (omega (e:Q)) (first e z:Q) (slopeAt z)

theorem bothPlaces {e z : Z} (he : e^2= -3) (m : Realized e z) :
    ∀ w ∈ ({e,-e} : Set Z), IsAzumaya Q (LocalAlg w z) ∧ Module.finrank Q (LocalAlg w z)=9 := by
  intro w hw
  obtain ⟨_,_,_,_,k⟩ := m.2 w hw
  have h : w^2= -3 := by rcases hw with rfl|k' <;> simp_all only [Set.mem_singleton_iff,neg_sq]
  have a : (w:Q)^2= -3 := by
    simpa only [map_pow,map_neg,map_ofNat,PadicInt.Coe.ringHom_apply] using
      congrArg PadicInt.Coe.ringHom h
  exact Cyclic.azumaya (primitive a).1 (by simp) (isUnit_iff_ne_zero.mpr k.1)
    (isUnit_iff_ne_zero.mpr k.2.1)

theorem localAlgebras : ∃ e z : Z, e^2= -3 ∧ red e=2 ∧
    (∀ y ∈ ({z,-z} : Set Z), Realized e y ∧ ∀ w ∈ ({e,-e} : Set Z),
      IsAzumaya Q (LocalAlg w y) ∧ Module.finrank Q (LocalAlg w y)=9) ∧
    fraction 3 (invariant e z)=↑((1:ℚ)/3) ∧ fraction 3 (invariant e (-z))=↑((2:ℚ)/3) := by
  obtain ⟨e,z,h,l,m,n,k,p,_⟩ := jump
  refine ⟨e,z,h,l,fun y hy => ?_,k,p⟩
  rcases hy with rfl|j
  · exact ⟨m,bothPlaces h m⟩
  obtain rfl := Set.mem_singleton_iff.mp j
  exact ⟨n,bothPlaces h n⟩

end Kummer
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
