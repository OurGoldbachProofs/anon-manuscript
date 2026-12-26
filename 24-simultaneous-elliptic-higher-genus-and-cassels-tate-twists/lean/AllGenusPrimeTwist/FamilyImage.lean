import AllGenusPrimeTwist.FamilyPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Express a saturated local image in the orthogonal triple coordinates.
The input rule only concerns affine points and four chosen unit representatives. -/
namespace AllGenusPrimeTwist.Sample
open Family Finset
variable {g : ℕ}

def unitLabel (x : ℤ) := x = 1 ∨ x = -1 ∨ x = 5 ∨ x = -5

def minus (x : ℤ) : F := if x < 0 then 1 else 0
def five (x : ℤ) : F := if x.natAbs = 5 then 1 else 0

def firstBit (t : ℤ → F) (l r : Fin g → ℤ) (k : Fin g) := t (l k) + t (r k)
def secondBit (t : ℤ → F) (l r : Fin g → ℤ) (k : Fin g) :=
  t (l k) + ∑ a ∈ univ.filter (k < ·), firstBit t l r a

def word (l r : Fin g → ℤ) (k : Fin g) : Six :=
  ![firstBit minus l r k,secondBit minus l r k,firstBit five l r k,secondBit five l r k,0,0]

def tailTerm (i k : Fin g) : Six := if i < k then ![0,0,0,1,0,0] else 0

theorem splitBits (t : ℤ → F) (i k : Fin g) (j : Fin 4)
    (eq : t (v j) + t (w j) = t (u j)) :
    let l := fun a => formL i a j
    let r := fun a => formR i a j
    firstBit t l r k = (if k = i then t (u j) else 0) ∧
      secondBit t l r k = (if k = i then t (v j) else if i < k then t 5 else 0) := by
  intro l r
  have e (a : Fin g) : firstBit t l r a = if a = i then t (u j) else 0 := by
    by_cases ha : a = i
    · subst a; simpa [firstBit,l,r,formL,formR] using eq
    simp [firstBit,l,r,formL,formR,ha,CharTwo.add_self_eq_zero]
  refine ⟨e k,?_⟩
  rw [secondBit]
  simp_rw [e]
  rw [sum_ite_eq']
  rcases lt_trichotomy k i with h | rfl | h
  · simp [l,formL,h,h.ne,not_lt.mpr h.le,CharTwo.add_self_eq_zero]
  · simp [l,formL]
  simp [l,formL,h,Ne.symm h.ne,not_lt.mpr h.le]

theorem pack (i : Fin g) (j : Fin 4) :
    word (fun k => formL i k j) (fun k => formR i k j) =
      tailTerm i + Pi.single i (probes j) := by
  have a := splitBits minus i (j := j)
  have b := splitBits five i (j := j)
  have sa : minus (v j)+minus (w j) = minus (u j) := by fin_cases j <;> decide +kernel
  have sb : five (v j)+five (w j) = five (u j) := by fin_cases j <;> decide +kernel
  have at_i : ![minus (u j),minus (v j),five (u j),five (v j),0,0] = probes j := by
    fin_cases j <;> decide +kernel
  funext k
  rw [word,(a k sa).1,(a k sa).2,(b k sb).1,(b k sb).2]
  by_cases hk : k = i
  · subst k; simpa [tailTerm] using at_i
  rw [Pi.add_apply,Pi.single_eq_of_ne hk,add_zero]
  by_cases h : i < k
  · simp [hk,h,tailTerm,minus,five]
  ext x
  fin_cases x <;> simp [hk,h,tailTerm]

def pointRule (f : ℕ → ℕ) (L : Submodule F (Fin g → Six)) : Prop :=
  ∀ (x : ℤ) (y : K), y ≠ 0 → y^2 = (rhs g f x : K) →
    ∀ (a : ℤ) (l r : Fin g → ℤ), unitLabel a → represents (3*(x-f 0)) a →
    (∀ k, unitLabel (l k) ∧ unitLabel (r k) ∧
      represents (3*(x-f (left k))) (l k) ∧ represents (3*(x-f (right k))) (r k)) →
    word l r ∈ L

theorem image (f : ℕ → ℕ) (h : pattern g f) (L : Submodule F (Fin g → Six))
    (dim : Module.finrank F L = 3*g) (law : pointRule f L) :
    L = LinearMap.range (assemble g) := by
  apply local_image _ dim
  intro i
  refine ⟨tailTerm i, fun j => ?_⟩
  obtain ⟨y,hy,eq⟩ := point f h i j
  rw [← pack i j]
  have hu : unitLabel (u j) := by fin_cases j <;> simp [u,unitLabel]
  have hv : unitLabel (v j) := by fin_cases j <;> simp [v,unitLabel]
  have hw : unitLabel (w j) := by fin_cases j <;> simp [w,unitLabel]
  have he : unitLabel 5 := Or.inr (Or.inr (Or.inl rfl))
  refine law _ y hy eq _ _ _ hu (base f h i j) (fun k => ⟨?_,?_,columns f h i k j⟩)
  · unfold formL; split_ifs <;> assumption
  unfold formR; split_ifs <;> assumption

end AllGenusPrimeTwist.Sample
