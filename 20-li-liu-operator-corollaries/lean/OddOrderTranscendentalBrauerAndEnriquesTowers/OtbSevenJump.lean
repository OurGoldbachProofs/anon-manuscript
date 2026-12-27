import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSevenNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Seven
open Kummer
theorem lift (a : Z) (v : ZMod 7) (n : v ≠ 0) (h : red a=v^2) :
    ∃ x : Z, x^2=a ∧ red x=v := by
  obtain ⟨x,hx⟩ := Surface.root_unit (p:=7) (a:=a) (by decide)
    (h.trans_ne (pow_ne_zero 2 n)) ⟨v,by rw [← sq]; exact h⟩
  have e : red x^2=v^2 := by rw [← map_pow,hx,h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k
  · exact ⟨x,hx,k⟩
  · exact ⟨-x,by rw [neg_sq,hx],by rw [map_neg,k,neg_neg]⟩

theorem roots : ∃ e z : Z, e^2= -3 ∧ red e=2 ∧ z^2= -19 ∧ red z=3 := by
  obtain ⟨e,a,b⟩ := lift (-3) 2 (by decide) (by rw [map_neg,map_ofNat]; decide)
  obtain ⟨z,c,d⟩ := lift (-19) 3 (by decide) (by rw [map_neg,map_ofNat]; decide)
  exact ⟨e,z,a,b,c,d⟩

def slopeAt (z : Z) : Q := z/7
def first (e z : Z) := z-3*e
def invariant (e z : Z) : ZMod 3 :=
  tame (first e z) (slopeAt z)-tame (first (-e) z) (slopeAt z)

theorem rootOfUnity (e : Z) (h : e^2= -3) (l : red e=2) :
    ∃ w : Z, w^2+w+1=0 ∧ 2*w= -1-e ∧ red w=2 := by
  obtain ⟨a,ha⟩ := (Ternary.two_unit (p:=7) (by decide)).exists_right_inv
  let w := a*(-1-e)
  have k : 2*w= -1-e := by dsimp [w]; rw [← mul_assoc,ha,one_mul]
  refine ⟨w,?_,k,?_⟩
  · apply mul_left_cancel₀ (show (4:Z) ≠ 0 by norm_num)
    linear_combination (2*w+1-e)*k+h
  · have f := congrArg red k
    rw [map_mul,map_ofNat,map_sub,map_neg,map_one,l] at f
    exact (by decide +kernel : ∀ v : ZMod 7, 2*v= -1-2 → v=2) _ f

theorem slopeVal {z : Z} (n : red z ≠ 0) : (slopeAt z).valuation= -1 := by
  have e : slopeAt z * ((7:ℕ):Q)=z := by unfold slopeAt; norm_num
  have h := congrArg Padic.valuation e
  rw [Padic.valuation_mul (left_ne_zero_of_mul (e.trans_ne (PadicInt.coe_ne_zero.mpr
    (unit n).ne_zero))) (by norm_num),Padic.valuation_p,valuation n] at h
  omega

theorem localChart (e z : Z) (he : e^2= -3) (hz : z^2= -19) (nz : red z ≠ 0)
    (nc : red (first e z) ≠ 0) :
    Chart false false false 0 2 (slopeAt z) ∧
    ∃ (p : Slot (branch false false (0:Q))) (q : Slot (branch true false (2:Q))),
      Presented (e:Q) false false 0 p ∧ Presented (e:Q) true false 2 q ∧
      Atlas p q (slopeAt z) (first e z) (slopeAt z) := by
  have a : (e:Q)^2= -3 := by simpa only [map_pow,map_neg,map_ofNat,PadicInt.Coe.ringHom_apply] using congrArg PadicInt.Coe.ringHom he
  have b : (z:Q)^2= -19 := by simpa only [map_pow,map_neg,map_ofNat,PadicInt.Coe.ringHom_apply] using congrArg PadicInt.Coe.ringHom hz
  have m : (e:Q) ≠ 0 := by intro k; norm_num [k] at a
  have j : slopeAt z ≠ 0 := div_ne_zero (PadicInt.coe_ne_zero.mpr (unit nz).ne_zero) (by norm_num)
  have c : ((first e z:Z):Q)=z-3*(e:Q) := by
    unfold first; push_cast; rw [show ((3:Z):Q)=3 from map_ofNat PadicInt.Coe.ringHom 3]
  refine ⟨?_,⟨-7,1,0,by norm_num [branch],by norm_num,one_ne_zero⟩,
    ⟨-3*e,1,-2,?_,mul_ne_zero (by norm_num) m,one_ne_zero⟩,?_,?_,?_⟩
  · simp only [Chart,branch,Bool.not_false,slopeAt,div_pow,b]; norm_num
  · norm_num [branch,mul_pow,a]
  · exact .inl ⟨by norm_num [line,Kummer.slope,offset],rfl,by norm_num⟩
  · exact .inl ⟨by simp [line,Kummer.slope,offset]; ring,rfl,rfl⟩
  refine ⟨PadicInt.coe_ne_zero.mpr (unit nc).ne_zero,j,.inl ⟨?_,?_⟩⟩
  · simp [cut,ratio,c,slopeAt]; ring
  · simp [ratio]

def Realized (e z : Z) :=
  Chart false false false 0 2 (slopeAt z) ∧
  ∀ w ∈ ({e,-e} : Set Z), ∃ (p : Slot (branch false false (0:Q)))
    (q : Slot (branch true false (2:Q))), Presented (w:Q) false false 0 p ∧
    Presented (w:Q) true false 2 q ∧ Atlas p q (slopeAt z) (first w z) (slopeAt z)

theorem values (e z : Z) (he : e^2= -3) (le : red e=2) (hz : z^2= -19)
    (lz : red z=3 ∨ red z= -3) :
    Realized e z ∧ invariant e z=(if red z=3 then 1 else 2) := by
  have n : red z ≠ 0 := by rcases lz with l|l <;> rw [l] <;> decide
  have f : red (first e z) ≠ 0 ∧ red (first (-e) z) ≠ 0 := by
    unfold first; rw [map_sub,map_sub,map_mul,map_mul,map_neg,map_ofNat,le]
    rcases lz with l|l <;> rw [l] <;> decide
  obtain ⟨b,c⟩ := localChart e z he hz n f.1
  refine ⟨⟨b,?_⟩,?_⟩
  · intro w hw
    rcases hw with rfl|j
    · exact c
    obtain rfl := Set.mem_singleton_iff.mp j
    exact (localChart _ _ (by rw [neg_sq,he]) hz n f.2).2
  unfold invariant tame first
  rw [slopeVal n,map_sub,map_sub,map_mul,map_mul,map_neg,map_ofNat,le]
  rcases lz with l|l <;> rw [l] <;> decide +kernel

theorem jump : ∃ e z : Z, e^2= -3 ∧ red e=2 ∧ Realized e z ∧ Realized e (-z) ∧
    fraction 3 (invariant e z)=↑((1:ℚ)/3) ∧
    fraction 3 (invariant e (-z))=↑((2:ℚ)/3) ∧ invariant e z ≠ invariant e (-z) := by
  obtain ⟨e,z,a,b,c,d⟩ := roots
  obtain ⟨r,v⟩ := values e z a b c (.inl d)
  obtain ⟨s,u⟩ := values e (-z) a b (by rw [neg_sq,c]) (.inr (by rw [map_neg,d]))
  rw [d,ite_eq_left rfl] at v
  rw [map_neg,d,ite_eq_right (by decide)] at u
  refine ⟨e,z,a,b,r,s,?_,?_,?_⟩
  · rw [v]; exact fraction_nat 3 1
  · rw [u]; exact fraction_nat 3 2
  rw [v,u]; decide
end Seven
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
