import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionAzumaya

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


namespace Descent

variable {R : Type*} [CommRing R]

def mul (M : R) (r s : R × R) : R × R :=
  (r.1*s.1 + M*r.2*s.2,r.1*s.2+r.2*s.1)

def norm (M : R) (t : R × R) : R := t.1^2-M*t.2^2

theorem norm_mul (M : R) (a b : R × R) : norm M (mul M a b) = norm M a * norm M b := by
  simp only [norm,mul]; ring

theorem shuffle (M : R) (a b c d : R × R) :
    mul M (mul M a b) (mul M c d) = mul M (mul M a c) (mul M b d) := by
  apply Prod.ext <;> simp only [mul] <;> ring

/-- A Hermitian matrix of rank one. Only its determinant equation is required. -/
structure Row (M : R) where
  u : R
  v : R
  x : R
  y : R
  eq : u*v = x^2 - M*y^2

variable {M : R}

def value (Q : Row M) (i : R × R) : R :=
  i.1^2 * Q.u + 2*i.1*i.2 * Q.x + i.2^2 * Q.v

def mixed (Q : Row M) (i j : R × R) : R × R :=
  (i.1*j.1*Q.u + (i.1*j.2+i.2*j.1)*Q.x + i.2*j.2*Q.v,
    (i.1*j.2-i.2*j.1)*Q.y)

theorem mixed_norm (Q : Row M) (i j : R × R) :
    norm M (mixed Q i j) = value Q i * value Q j := by
  simp only [norm,mixed,value]
  linear_combination -(i.1*j.2-i.2*j.1)^2 * Q.eq

theorem mixed_comp (Q : Row M) (i j k : R × R) :
    mul M (mixed Q i j) (mixed Q j k) = value Q j • mixed Q i k := by
  apply Prod.ext
  · simp only [mul,mixed,Prod.smul_fst,smul_eq_mul,value]
    linear_combination (i.1*j.2-i.2*j.1)*(j.1*k.2-j.2*k.1)*Q.eq
  · simp only [mul,mixed,Prod.smul_snd,smul_eq_mul,value]
    ring

abbrev Slot (Q : Row M) := {i : R × R // IsUnit (value Q i)}

noncomputable def den {Q : Row M} (i : Slot Q) : R := ↑(i.property.unit⁻¹)

theorem inv_ok {Q : Row M} (i : Slot Q) : value Q i.val * den i = 1 :=
  i.property.unit.val_inv

noncomputable def step {Q : Row M} (i j : Slot Q) : R × R :=
  den j • mixed Q i.val j.val

theorem step_norm {Q : Row M} (i j : Slot Q) :
    value Q j.val * norm M (step i j) = value Q i.val := by
  have e (r : R) (t : R × R) : norm M (r • t) = r^2 * norm M t := by
    simp only [norm,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  rw [step,e,mixed_norm]
  linear_combination value Q i.val * (1+value Q j.val * den j) * inv_ok j

theorem step_comp {Q : Row M} (i j k : Slot Q) :
    mul M (step i j) (step j k) = step i k := by
  have e (r s : R) (x y : R × R) : mul M (r • x) (s • y) = (r*s) • mul M x y := by
    apply Prod.ext <;> simp only [mul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [step,step,step,e,mixed_comp,smul_smul,mul_comm _ (value Q j.val),
    ← mul_assoc,inv_ok,one_mul]

variable {A B : Row M}

abbrev Patch (A B : Row M) := Slot A × Slot B

noncomputable def parameter (i : Patch A B) : R := value B i.2.val * den i.1

theorem unit_parameter (i : Patch A B) : IsUnit (parameter i) :=
  i.2.property.mul (i.1.property.unit⁻¹).isUnit

noncomputable def shift (i j : Patch A B) : R × R :=
  mul M (step i.2 j.2) (step j.1 i.1)

theorem shift_comp (i j k : Patch A B) :
    mul M (shift i j) (shift j k) = shift i k := by
  have comm (a b : R × R) : mul M a b = mul M b a := by
    apply Prod.ext <;> simp only [mul] <;> ring
  rw [shift,shift,shift,shuffle,step_comp,comm (step j.1 i.1),step_comp]

theorem shift_norm (i j : Patch A B) :
    parameter i = parameter j * norm M (shift i j) := by
  apply i.1.property.mul_right_cancel
  rw [parameter,parameter,shift,norm_mul]
  calc
    _ = value B i.2.val := by rw [mul_assoc,mul_comm (den _),inv_ok,mul_one]
    _ = (value B j.2.val * norm M (step i.2 j.2)) * (value A j.1.val * den j.1) := by
      rw [step_norm,inv_ok,mul_one]
    _ = _ := by
      rw [← step_norm j.1 i.1]
      ring

theorem shift_unit (i j : Patch A B) : IsUnit (norm M (shift i j)) := by
  have t := unit_parameter i
  rw [shift_norm i j] at t
  exact (IsUnit.mul_iff.mp t).2

noncomputable def glue (i j : Patch A B) :
    QAlg M (parameter i) ≃ₐ[R] QAlg M (parameter j) :=
  normChange (shift i j).1 (shift i j).2 (↑((shift_unit i j).unit⁻¹))
    (shift_norm i j) (shift_unit i j).unit.val_inv

theorem glue_apply (i j : Patch A B) (q : QAlg M (parameter i)) :
    glue i j q = ⟨q.re,q.imI,(shift i j).1*q.imJ + M*(shift i j).2*q.imK,
      (shift i j).2*q.imJ + (shift i j).1*q.imK⟩ := rfl

theorem cocycle (i j k : Patch A B) :
    (glue i j).trans (glue j k) = glue i k := by
  apply AlgEquiv.ext
  intro q
  have h := shift_comp i j k
  apply QuaternionAlgebra.ext
  · rfl
  · rfl
  · simp only [AlgEquiv.trans_apply,glue_apply]
    rw [← h]; simp only [mul]; ring
  · simp only [AlgEquiv.trans_apply,glue_apply]
    rw [← h]; simp only [mul]; ring

theorem azumaya (hm : IsUnit M) (h₂ : IsUnit (2:R)) (i : Patch A B) :
    IsAzumaya R (QAlg M (parameter i)) :=
  quaternion_azumaya h₂ hm (unit_parameter i)

variable {F : Type*} [Field F] [NeZero (2:F)] {m u v x y z : F}

def firstRow (h : On m u v x y z) : Row m := ⟨u,v,x,y,h.1⟩

def secondRow (h : On m u v x y z) : Row m := ⟨u+v,u+2*v,x,z,h.2⟩

def basic (i : F × F) : Prop := i = (1,0) ∨ i = (0,1) ∨ i = (1,1)

theorem hit (Q : Row m) (nz : Q.u = 0 → Q.v = 0 → Q.x = 0 → False) :
    ∃ i : Slot Q, basic i.val := by
  by_cases a : Q.u = 0
  · by_cases b : Q.v = 0
    · refine ⟨⟨(1,1),?_⟩,.inr (.inr rfl)⟩
      simp [value,a,b,isUnit_iff_ne_zero,NeZero.ne (2:F)]
      exact nz a b
    exact ⟨⟨(0,1),by simpa [value] using isUnit_iff_ne_zero.mpr b⟩,.inr (.inl rfl)⟩
  exact ⟨⟨(1,0),by simpa [value] using isUnit_iff_ne_zero.mpr a⟩,.inl rfl⟩

theorem cover (h : On m u v x y z) (hm : m ≠ 0) (nz : Nonzero u v x y z) :
    ∃ i : Patch (firstRow h) (secondRow h), basic i.1.val ∧ basic i.2.val := by
  have t (a : u = 0) (b : v = 0) (c : x = 0) : False := by
    have e := h
    simp [On,a,b,c,hm] at e
    exact nz ⟨a,b,c,e.1,e.2⟩
  obtain ⟨i,hi⟩ := hit (firstRow h) t
  obtain ⟨j,hj⟩ := hit (secondRow h) (by
    change u+v = 0 → u+2*v = 0 → x = 0 → False
    intro a b
    exact t (by linear_combination 2*a-b) (by linear_combination b-a))
  exact ⟨(i,j),hi,hj⟩

omit [NeZero (2:F)] in
theorem original (h : On m u v x y z) (a : u ≠ 0) (b : u+v ≠ 0) :
    ∃ i : Patch (firstRow h) (secondRow h),
    i.1.val = (1,0) ∧ i.2.val = (1,0) ∧ parameter i = (u+v)/u := by
  let i : Slot (firstRow h) := ⟨(1,0),by simp [value,firstRow,isUnit_iff_ne_zero,a]⟩
  let j : Slot (secondRow h) := ⟨(1,0),by simp [value,secondRow,isUnit_iff_ne_zero,b]⟩
  refine ⟨(i,j),rfl,rfl,(eq_div_iff a).mpr ?_⟩
  have e : u * den i = 1 := by
    convert inv_ok i using 2
    simp [i,value,firstRow]
  change value (secondRow h) j.val * den i * u = u+v
  rw [mul_assoc,mul_comm (den i),e,mul_one]
  simp [value,j,secondRow]

/-- After splitting, the changes of coordinates lift to diagonal matrices
with entries 1 and this scalar. -/
def character (s : R) (a : R × R) : R := a.1 - s * a.2

theorem character_comp (s : R) (hs : M = s^2) (i j k : Patch A B) :
    character s (shift i j) * character s (shift j k) = character s (shift i k) := by
  rw [← shift_comp i j k]
  simp only [character,mul]
  linear_combination -(shift i j).2 * (shift j k).2 * hs

theorem character_unit (s : R) (hs : M = s^2) (i j : Patch A B) :
    IsUnit (character s (shift i j)) := by
  have e : character s (shift i j) * character (-s) (shift i j) = norm M (shift i j) := by
    unfold character norm
    linear_combination (shift i j).2^2 * hs
  apply (IsUnit.mul_iff.mp (e.symm ▸ shift_unit i j)).1

def splitMatrix (s b : R) (q : QAlg M b) : Matrix (Fin 2) (Fin 2) R :=
  !![q.re + s*q.imI, b*(q.imJ + s*q.imK); q.imJ - s*q.imK, q.re - s*q.imI]

def changeMatrix (t : R) : Matrix (Fin 2) (Fin 2) R := !![1,0;0,t]

theorem intertwine (s : R) (hs : M = s^2) (i j : Patch A B) (q : QAlg M (parameter i)) :
    splitMatrix s (parameter j) (glue i j q) * changeMatrix (character s (shift i j)) =
    changeMatrix (character s (shift i j)) * splitMatrix s (parameter i) q := by
  have he := shift_norm i j
  rw [glue_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [splitMatrix,changeMatrix,Matrix.mul_apply,Fin.sum_univ_two,
    character]
  all_goals
    simp only [norm] at he
    subst M
    first | ring1 | linear_combination -(q.imJ + s*q.imK) * he

end Descent

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
