import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSymbols
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSlots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Kummer
variable {K : Type*} [Field K] {F G : K}
variable (p : Slot F) (q : Slot G) (r : K)

def ratio := q.B*r/p.B
def cut := q.A-ratio p q r*p.A
def plus := q.A+ratio p q r*p.A
def tail := ratio p q r*(p.A^2+p.B^2*F)-2*p.A*q.A

theorem scaleB : ratio p q r*p.B=q.B*r := div_mul_cancel₀ _ p.right

theorem relation (e : G=r^2*F) :
    q.A^2-(ratio p q r)^2*(p.B^2*F)=q.U^3 := by
  rw [← mul_assoc,← mul_pow,scaleB,mul_pow,mul_assoc,← e,q.norm]

theorem normAtCut (e : G=r^2*F) :
    cut p q r*plus p q r=Cyclic.norm (ratio p q r) q.U 0 (-p.U) := by
  rw [Cyclic.normTwo,show (-p.U)^3= -(p.U^3) by ring,← p.norm,← relation p q r e]
  unfold cut plus; ring

theorem normAtPole (e : G=r^2*F) :
    ratio p q r*tail p q r=Cyclic.norm (cut p q r) (-q.U) 0 1 := by
  rw [Cyclic.normTwo,show (-q.U)^3= -(q.U^3) by ring,← relation p q r e]
  unfold cut tail; ring

def Atlas (a b : K) := a ≠ 0 ∧ b ≠ 0 ∧
    ((a=cut p q r ∧ b=ratio p q r) ∨
      (a=cut p q r ∧ b=(tail p q r)⁻¹) ∨ (a=(plus p q r)⁻¹ ∧ b=ratio p q r))

theorem coverage [CharZero K] : ∃ a b, Atlas p q r a b := by
  by_cases z : ratio p q r=0
  · refine ⟨_,_,?_,?_,.inr (.inl ⟨rfl,rfl⟩)⟩
    · simpa [cut,z] using q.left
    · simp [tail,z,p.left,q.left]
  by_cases k : cut p q r=0
  · have j : q.A=ratio p q r*p.A := sub_eq_zero.mp k
    have h : plus p q r=2*q.A := by unfold plus; linear_combination -j
    exact ⟨_,_,inv_ne_zero (by rw [h]; exact mul_ne_zero (by norm_num) q.left),z,
      .inr (.inr ⟨rfl,rfl⟩)⟩
  exact ⟨_,_,k,z,.inl ⟨rfl,rfl⟩⟩

theorem atlas {e : K} [CharZero K] (he : e^2= -3)
    (b i j : Bool) (x u : K) (hx : i=true → x=0) (hu : j=true → u=0) :
    ∃ (f : Slot (branch b i x)) (g : Slot (branch (!b) j u)) (a c : K),
      Presented e b i x f ∧ Presented e (!b) j u g ∧ Atlas f g r a c := by
  obtain ⟨f,hf⟩ := slots he b i x hx
  obtain ⟨g,hg⟩ := slots he (!b) j u hu
  obtain ⟨a,c,h⟩ := coverage f g r
  exact ⟨f,g,a,c,hf,hg,h⟩

open Cyclic
theorem replaceNorm {a b c u v l : K} (x : a ≠ 0) (y : b ≠ 0) (z : c⁻¹ ≠ 0)
    (e : b*c=Cyclic.norm a u v l) : sym a c⁻¹=sym a b := by
  have n : c ≠ 0 := fun h => z (by rw [h,inv_zero])
  have h := kill x (mul_ne_zero y n) u v l e
  rw [Cyclic.mul x y n] at h
  have j := Cyclic.mul x z n
  rw [inv_mul_cancel₀ n,show sym a 1=0 from kill x one_ne_zero 1 0 0 (by simp [Cyclic.norm])] at j
  exact add_right_cancel (j.symm.trans h.symm)

theorem agree {a b : K} (e : G=r^2*F) (h : Atlas p q r a b)
    (t : ratio p q r ≠ 0) (c : cut p q r ≠ 0) : sym a b=sym (cut p q r) (ratio p q r) := by
  rcases h with ⟨x,y,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rfl
  · exact replaceNorm c t y (normAtPole p q r e)
  rw [Cyclic.flip x t,replaceNorm t c x (normAtCut p q r e),Cyclic.flip c t]

theorem pulled (y : K) (e : y^2=F) (g : G=r^2*F) {a b : K} (h : Atlas p q r a b)
    (t : ratio p q r ≠ 0) (c : cut p q r ≠ 0) (u : p.U ≠ 0) (v : q.U ≠ 0) :
    sym a b=sym (p.A+p.B*y) (q.A+q.B*(r*y))+sym (p.A-p.B*y) (q.A-q.B*(r*y)) := by
  have l : (p.A+p.B*y)*(p.A-p.B*y)=p.U^3 := by linear_combination p.norm-p.B^2*e
  have m : (q.A+q.B*(r*y))*(q.A-q.B*(r*y))=q.U^3 := by linear_combination q.norm+q.B^2*(g-r^2*e)
  have n := l.trans_ne (pow_ne_zero 3 u)
  have k := m.trans_ne (pow_ne_zero 3 v)
  rw [agree p q r g h t c]
  symm
  apply transfer (left_ne_zero_of_mul n) (right_ne_zero_of_mul n) (left_ne_zero_of_mul k)
    (right_ne_zero_of_mul k) t c _ _ l m
  · unfold cut; linear_combination -y*scaleB p q r
  · unfold cut; linear_combination y*scaleB p q r

theorem changeBoth {f g v w : K} (a : f ≠ 0) (b : g ≠ 0) (c : v ≠ 0) (d : w ≠ 0) :
    sym (f*v^3) (g*w^3)=sym f g := by
  rw [rescale (mul_ne_zero a (pow_ne_zero 3 c)) b d,Cyclic.flip (mul_ne_zero a (pow_ne_zero 3 c)) b,
    rescale b a c,Cyclic.flip a b]

theorem reverseSlope (n : r ≠ 0) : ratio q p r⁻¹=(ratio p q r)⁻¹ ∧
    cut q p r⁻¹= -cut p q r/ratio p q r := by
  have a := p.right
  have b := q.right
  unfold cut ratio
  constructor <;> field_simp; ring
end Kummer
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
