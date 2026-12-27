import TranscendentalK3AndEtaleBrauerObstructions.TkeDescent
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceBrauer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Family
open Surface

/-- The point at infinity and the affine points on the base cubic. -/
def Base {F : Type*} [Field F] : Option (F × F) → Prop
  | none => (1:F)^2*0 = 0^3+0*0^2
  | some (x,y) => y^2 = x^3+x

theorem finiteBase (P : Option (ℚ × ℚ)) :
    Base P ↔ P = none ∨ P = some (0,0) := by
  cases P with
  | none => simp [Base]
  | some p =>
    obtain ⟨x,y⟩ := p
    constructor
    · intro h; obtain ⟨a,b⟩ := Descent.affine x y h; simp [a,b]
    · simp only [Option.some.injEq,reduceCtorEq,false_or]
      rintro e
      simp [Base,(Prod.mk.inj e).1,(Prod.mk.inj e).2]

def parameter {F : Type*} [Field F] : Option (F × F) → F × F
  | none => (1,0)
  | some (x,_) => (x^2+10*x+1,x)

def mode {F : Type*} [Field F] (M : ℕ) : F := (5*((M%8 : ℕ):F)-13)/4

theorem oddMode {F : Type*} [Field F] [CharZero F] {L : List ℕ}
    (h : Factors L) (o : Odd L.length) : (mode L.prod : F) = 3 := by
  rw [mode,mod_eight h o]
  norm_num

theorem evenResidue {L : List ℕ} (h : Factors L) (e : Even L.length) :
    L.prod%8 = 1 := by
  have a : Factors (5::L) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h'
    · decide
    · exact h p h'
  have m := mod_eight a (by rw [List.length_cons,Nat.odd_add_one,Nat.not_odd_iff_even]; exact e)
  rcases residue h with h|h
  · exact h
  rw [List.prod_cons,Nat.mul_mod,h] at m
  contradiction

theorem evenMode {F : Type*} [Field F] [CharZero F] {L : List ℕ}
    (h : Factors L) (e : Even L.length) : (mode L.prod : F) = -2 := by
  rw [mode,evenResidue h e]
  norm_num

variable {F : Type*} [Field F]

def first (M u v x y : F) := u*v-x^2+M*y^2
def second (c M u v x z : F) := u^2+c*u*v+2*v^2-x^2+M*z^2

def third (c M u v x y z : F) :=
  first M u v x y + second c M u v x z + u^2+(c-1)*u*v+2*v^2 +
  (-u^2-2*v^2+(1+c)*u*v)/((1+c)^2-8)-x^2/2+M*z^2

def Equations (c M s t u v x y z : F) : Prop :=
  let B := second c M u v x z
  let A := first M u v x y + B
  s*A+t*B = 0 ∧ s*B+t*third c M u v x y z = 0

def Fibre (c M s t : F) : Prop :=
  ∃ u v x y z, Equations c M s t u v x y z ∧ Nonzero u v x y z

def Total (M : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ P : Option (K × K), Base P ∧ Fibre (mode M) (M:K) (parameter P).1 (parameter P).2

theorem rationalReduction (M : ℕ) :
    Total M ℚ ↔ Fibre (mode M) (M:ℚ) 1 0 := by
  constructor
  · rintro ⟨P,h,t⟩
    rcases (finiteBase P).mp h with rfl|rfl <;> simpa [parameter] using t
  exact fun h => ⟨none,by simp [Base],h⟩

theorem special (M u v x y z : F) :
    Equations 3 M 1 0 u v x y z ↔ On M u v x y z := by
  simp only [Equations,one_mul,zero_mul,add_zero,first,second,On]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · linear_combination a-b
    · linear_combination b
  · rintro ⟨a,b⟩
    constructor
    · linear_combination a+b
    · linear_combination b

theorem oddFibre (M : F) : Fibre 3 M 1 0 ↔ Soluble M := by
  simp only [Fibre,Soluble,special]

theorem companion (M : F) :
    Equations (-2) M 1 0 1 1 1 0 0 ∧ Nonzero (1:F) 1 1 0 0 := by
  refine ⟨?_,by simp [Nonzero]⟩
  unfold Equations first second
  constructor <;> ring

theorem fibrePoint [CharZero F] {L : List ℕ} (h : Factors L) (s : Soluble (L.prod:F)) :
    Fibre (mode L.prod) (L.prod:F) 1 0 := by
  rcases Nat.even_or_odd L.length with e|o
  · rw [evenMode h e]
    exact ⟨1,1,1,0,0,companion _⟩
  rw [oddMode h o,oddFibre]
  exact s

theorem locals {L : List ℕ} (h : Factors L) :
    Total L.prod ℝ ∧ ∀ p : ℕ, ∀ [Fact p.Prime], Total L.prod ℚ_[p] :=
  ⟨⟨none,by simp [Base],fibrePoint h (real_place L.prod)⟩,
   fun p _ => ⟨none,by simp [Base],fibrePoint h (padic_place h p)⟩⟩

theorem parity {L : List ℕ} (h : Factors L) (nd : L.Nodup) :
    Total L.prod ℚ ↔ Even L.length := by
  rw [rationalReduction]
  constructor
  · intro g
    by_contra e
    have o := Nat.not_even_iff_odd.mp e
    rw [oddMode h o,oddFibre] at g
    exact obstruction h nd o g
  · intro e
    rw [evenMode h e]
    exact ⟨1,1,1,0,0,companion _⟩

end Family
end TranscendentalK3AndEtaleBrauerObstructions
