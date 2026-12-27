import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbKummer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Kummer
variable {K : Type*} [Field K]
def slope (e : K) (b : Bool) := if b then e else 1
def offset (b : Bool) : K := if b then 1 else 7
def line (e : K) (b : Bool) (x : K) := slope e b*(x+offset b)
def revLine (e : K) (b : Bool) (q : K) := slope e b*(1+offset b*q)

structure Slot (F : K) where
  A : K
  B : K
  U : K
  norm : A^2-B^2*F=U^3
  left : A ≠ 0
  right : B ≠ 0

theorem firstForm {e : K} (he : e^2= -3) (b : Bool) (x : K) :
    branch b false x=x^3+line e b x^2 := by
  cases b <;> simp [line,slope,offset,branch,mul_pow,he]; ring

theorem nextForm {e : K} (he : e^2= -3) (b : Bool) (q : K) :
    branch b true q=q*(1+q*revLine e b q^2) := by
  cases b <;> simp [revLine,slope,offset,branch,mul_pow,he] <;> ring

def moveA (a F : K) := a*(1+3*F)+F*(3+F)
def moveB (a F : K) := 1+3*F+a*(3+F)

theorem moves (a y F : K) (h : y^2=F) :
    moveA a F+moveB a F*y=(a+y)*(1+y)^3 := by
  rw [← h]; unfold moveA moveB; ring

theorem movesNorm (a F : K) : moveA a F^2-moveB a F^2*F=(a^2-F)*(1-F)^3 := by
  unfold moveA moveB; ring

theorem infinityMove {q H y : K} (n : q ≠ 0) (h : y^2=q*(1+q*H^2))
    (m : 1+q*H^2 ≠ 0) :
    1/(1+q*H^2)-H/(1+q*H^2)^2*y=(y/q^2-H/q)*(q/y)^3 := by
  have ny : y ≠ 0 := fun e => mul_ne_zero n m (by rw [← h,e]; simp)
  field_simp
  linear_combination (y*(1+q*H^2)-H*(y^2+q*(1+q*H^2)))*h

/-- Standard open sets where the displayed rational expressions are regular. -/
def Presented (e : K) (b i : Bool) (x : K) (p : Slot (branch b i x)) :=
  if i then
    let H := revLine e b x
    let M := 1+x*H^2
    M ≠ 0 ∧ p.A=1/M ∧ p.B= -H/M^2 ∧ p.U=1/M
  else
    let a := -line e b x
    let F := branch b false x
    (p.A=a ∧ p.B=1 ∧ p.U= -x) ∨
    (1-F ≠ 0 ∧ p.A=moveA a F ∧ p.B=moveB a F ∧ p.U= -x*(1-F))

variable [CharZero K] {e : K}

theorem slopeNe (he : e^2= -3) (b : Bool) : slope e b ≠ 0 := by
  cases b
  · exact one_ne_zero
  · change e ≠ 0
    rintro rfl; norm_num at he

theorem slots (he : e^2= -3) (b i : Bool) (x : K) (chart : i=true → x=0) :
    ∃ p : Slot (branch b i x), Presented e b i x p := by
  cases i
  · let a := -line e b x
    let F := branch b false x
    have f : a^2-F=(-x)^3 := by unfold a F; rw [firstForm he]; ring
    by_cases n : a=0
    · have v : x= -offset b := eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp (neg_eq_zero.mp n : slope e b*(x+offset b)=0)).resolve_left (slopeNe he b))
      have q : F= -343 ∨ F= -1 := by
        rcases b with _|_ <;> rw [n,v] at f <;> norm_num [offset] at f <;> grind
      have r : 1-F ≠ 0 ∧ moveA a F ≠ 0 ∧ moveB a F ≠ 0 := by
        rcases q with h|h <;> norm_num [h,n,moveA,moveB]
      refine ⟨⟨moveA a F,moveB a F,-x*(1-F),?_,r.2.1,r.2.2⟩,.inr ⟨r.1,rfl,rfl,rfl⟩⟩
      rw [movesNorm,f,mul_pow]
    refine ⟨⟨a,1,-x,by simpa using f,n,one_ne_zero⟩,.inl ⟨rfl,rfl,rfl⟩⟩
  · have hx := chart rfl
    subst x
    refine ⟨⟨1,-slope e b,1,?_,one_ne_zero,neg_ne_zero.mpr (slopeNe he b)⟩,?_⟩
    · simp [nextForm he]
    · simp [Presented,revLine]

omit [CharZero K] in
theorem infinityNorm (q H : K) (m : 1+q*H^2 ≠ 0) :
    (1/(1+q*H^2))^2-(-H/(1+q*H^2)^2)^2*(q*(1+q*H^2))=(1/(1+q*H^2))^3 := by
  field_simp
  ring
end Kummer
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
