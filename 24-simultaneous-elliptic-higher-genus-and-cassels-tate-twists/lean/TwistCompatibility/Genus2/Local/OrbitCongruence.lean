import TwistCompatibility.Genus2.Family.ExtensionOperators

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

abbrev Mat := Matrix (Fin 4) (Fin 4) 𝔹

/-- Weil form in the given coordinates, with all off-diagonal entries one. -/
def J : Mat := operator alternating

def pull {K : Type} [Semiring K] (P A : Matrix (Fin 4) (Fin 4) K) := Pᵀ * A * P

def Sp (P : Mat) := pull P J = J

def Congruent (A B : Mat) := ∃ P, Sp P ∧ pull P A = B

theorem J_sq : J * J = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem J_symm : J.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

variable {P Q A B C : Mat}

theorem pull_mul {K : Type} [CommSemiring K] (P Q A : Matrix (Fin 4) (Fin 4) K) :
    pull (P*Q) A = pull Q (pull P A) := by
  simp only [pull,transpose_mul,mul_assoc]

theorem pull_one {K : Type} [Semiring K] (A : Matrix (Fin 4) (Fin 4) K) :
    pull 1 A = A := by simp [pull]

theorem pull_symm (P : Mat) (h : A.IsSymm) : (pull P A).IsSymm := by
  change Aᵀ = A at h
  unfold Matrix.IsSymm pull
  rw [transpose_mul,transpose_mul,transpose_transpose,h,mul_assoc]

theorem Sp.mul (h : Sp P) (k : Sp Q) : Sp (P * Q) := by
  change pull Q J = J at k
  unfold Sp
  rw [pull_mul,h,k]

theorem Sp.inverse (h : Sp P) : ∃ Q, Sp Q ∧ Q * P = 1 ∧ P * Q = 1 := by
  let Q := J * (Pᵀ * J)
  have hq : Q * P = 1 := by
    change J * (Pᵀ * J) * P = 1
    rw [mul_assoc,show Pᵀ * J * P = J from h,J_sq]
  have hp := mul_eq_one_comm.mp hq
  refine ⟨Q,?_,hq,hp⟩
  change pull Q J = J
  calc
    _ = pull Q (pull P J) := congrArg (pull Q) h.symm
    _ = _ := by rw [←pull_mul,hp,pull_one]

theorem Sp.dual (h : Sp P) : P * J * Pᵀ = J := by
  have hq : J * (Pᵀ * J) * P = 1 := by
    rw [mul_assoc,show Pᵀ * J * P = J from h,J_sq]
  have hp := mul_eq_one_comm.mp hq
  calc
    _ = (P * (J * (Pᵀ * J))) * J := by simp only [mul_assoc,J_sq,mul_one]
    _ = _ := by rw [hp,one_mul]

theorem Congruent.refl (A : Mat) : Congruent A A :=
  ⟨1,pull_one J,pull_one A⟩

theorem Congruent.symm (h : Congruent A B) : Congruent B A := by
  obtain ⟨P,hP,rfl⟩ := h
  obtain ⟨Q,hQ,_,hp⟩ := hP.inverse
  exact ⟨Q,hQ,by rw [←pull_mul,hp,pull_one]⟩

theorem Congruent.trans (h : Congruent A B) (k : Congruent B C) : Congruent A C := by
  obtain ⟨P,hP,rfl⟩ := h
  obtain ⟨Q,hQ,rfl⟩ := k
  exact ⟨P * Q,hP.mul hQ,pull_mul P Q A⟩

theorem pull_rank {K : Type} [Field K] {P Q : Matrix (Fin 4) (Fin 4) K}
    (hp : P * Q = 1) (A : Matrix (Fin 4) (Fin 4) K) : (pull P A).rank = A.rank := by
  have le (X Y : Matrix (Fin 4) (Fin 4) K) : (pull X Y).rank ≤ Y.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine le_antisymm (le P A) ?_
  have t := le Q (pull P A)
  rwa [←pull_mul,hp,pull_one] at t

theorem Sp.rank (h : Sp P) (A : Mat) : (pull P A).rank = A.rank := by
  obtain ⟨_,_,_,hp⟩ := h.inverse
  exact pull_rank hp A

theorem Sp.shift (h : Sp P) (A : Mat) : pull P (A+J) = pull P A + J := by
  unfold pull
  rw [mul_add,add_mul,show Pᵀ * J * P = J from h]

theorem Sp.sandwich (h : Sp P) (A : Mat) :
    pull P A * J * pull P A = pull P (A * J * A) := by
  calc
    _ = Pᵀ * A * (P * J * Pᵀ) * A * P := by simp only [pull,mul_assoc]
    _ = _ := by rw [h.dual]; simp only [pull,mul_assoc]

theorem Sp.injective (h : Sp P) : Function.Injective (pull P) := by
  obtain ⟨Q,_,_,hp⟩ := h.inverse
  intro X Y he
  have ht := congrArg (pull Q) he
  rwa [←pull_mul,←pull_mul,hp,pull_one,pull_one] at ht

theorem Congruent.sandwich_iff (h : Congruent A B) : A * J * A = 0 ↔ B * J * B = 0 := by
  obtain ⟨P,hP,rfl⟩ := h
  rw [hP.sandwich,←hP.injective.eq_iff (a := A * J * A) (b := 0)]
  simp [pull]

/-- Vanishing diagonal on a symmetric form is invariant in characteristic two. -/
theorem pull_alternating (P : Mat) (hs : A.IsSymm) (hd : ∀ i, A i i = 0) :
    ∀ i, pull P A i i = 0 := by
  intro i
  simp only [pull,Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,transpose_apply,hd]
  simp only [show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show ((Fin.succ 0).succ : Fin 4) = 2 from rfl,
    show ((Fin.succ 0).succ.succ : Fin 4) = 3 from rfl,hs.apply 0 1,hs.apply 0 2,hs.apply 0 3,hs.apply 1 2,
    hs.apply 1 3,hs.apply 2 3]
  ring_nf
  simp [CharTwo.two_eq_zero]

def signature (A : Mat) : ℕ × ℕ × Bool :=
  (A.rank,(A+J).rank,decide (∀ i, A i i = 0))

theorem Congruent.invariant (h : Congruent A B) (hs : A.IsSymm) :
    signature A = signature B := by
  have ha (X Y : Mat) (he : Congruent X Y) (hx : X.IsSymm) :
      (∀ i, X i i = 0) → ∀ i, Y i i = 0 := by
    obtain ⟨P,_,rfl⟩ := he
    exact pull_alternating P hx
  obtain ⟨P,hP,rfl⟩ := h
  have h' : Congruent A (pull P A) := ⟨P,hP,rfl⟩
  have hb := propext (Iff.intro (ha _ _ h' hs) (ha _ _ h'.symm (pull_symm P hs)))
  simp only [signature,← hP.shift,hP.rank,hb]


end TwistCompatibility.Genus2.Local.Orbit
