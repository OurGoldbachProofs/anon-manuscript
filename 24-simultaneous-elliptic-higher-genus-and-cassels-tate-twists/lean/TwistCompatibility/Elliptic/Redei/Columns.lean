import TwistCompatibility.Elliptic.Redei.Independent

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]

def symbol (a : ℤ) (p : ℕ) : Bit := if jacobiSym a p = -1 then 1 else 0

def minus (p : ℕ) : Bit := if p % 4 = 3 then 1 else 0

def two (p : ℕ) : Bit := if p % 8 = 3 ∨ p % 8 = 5 then 1 else 0

def star (p : ℕ) : ℤ := if p % 4 = 1 then p else -(p : ℤ)

def residue (D : ℤ) : Fin 8 := ⟨(D % 8).toNat,by omega⟩

def unit (l : Label) := 2 * (l.val % 4) + 1

def negative (l : Label) : Bit := if l.val < 4 then 0 else 1

def qResidue (l : Label) : ℕ := if l.val < 4 then unit l else 8 - unit l

/-- The dyadic prime discriminant. A value of 1 means there is no dyadic column. -/
def delta (D : Fin 8) (l : Label) : ℤ :=
  let a := D.val * unit l
  if a % 4 = 1 then 1 else if a % 2 = 1 then -4 else if a % 8 = 2 then 8 else -8

def atNew (δ : ℤ) (q : ℕ) : Bit :=
  if δ = -4 then minus q else if δ = 8 then two q else minus q + two q

def qRow (l : Label) (p : ℕ) (z : Bit) := z + negative l * minus p

def qCol (l : Label) (p : ℕ) (z : Bit) := qRow l p z + minus (qResidue l) * minus p

def diagTwo (p : ι → ℕ) (l : Label) := (∑ i, two (p i)) + two (qResidue l)

variable [DecidableEq ι]

/-- Old odd rows and columns, with the diagonal completed against q and
the dyadic column when present. -/
def oddEntry (p : ι → ℕ) (D : Fin 8) (l : Label) (i : ι) (z : Bit) (j : ι) :=
  if j = i then
    (∑ k, if k = i then 0 else symbol (star (p k)) (p i)) + qCol l (p i) z +
      (if delta D l = 1 then 0 else symbol (delta D l) (p i))
  else symbol (star (p i)) (p j)

def oddColumn (p : ι → ℕ) (D : Fin 8) (l : Label) (i : ι) (z : Bit) : Option ι → Bit
  | none => qRow l (p i) z
  | some j => oddEntry p D l i z j

/-- When 2 ramifies its index in the full matrix is some none. -/
def extended (p : ι → ℕ) (D : Fin 8) (l : Label) (i : ι) (z : Bit) :
    Option (Option ι) → Bit
  | none => qRow l (p i) z
  | some none => two (p i)
  | some (some j) => oddEntry p D l i z j

def dyadic (p : ι → ℕ) (D : Fin 8) (l : Label) : Option (Option ι) → Bit
  | none => atNew (delta D l) (qResidue l)
  | some none => diagTwo p l
  | some (some j) => symbol (delta D l) (p j)

/-- Actual matrix rank in both sizes. Variables z denote the signed
nonsquare bits at the old odd primes. -/
def full (p : ι → ℕ) (D : Fin 8) (l : Label) (z : ι → Bit) : Prop :=
  if delta D l = 1 then
    (complete (fun i => oddColumn p D l i (z i))).rank = Fintype.card ι
  else
    (complete (withFixed (fun i => extended p D l i (z i)) (dyadic p D l))).rank =
      Fintype.card (Option ι)

theorem change_old (p : ι → ℕ) (D : Fin 8) (l : Label) (i j : ι) :
    oddEntry p D l i 0 j + oddEntry p D l i 1 j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [oddEntry, ↓reduceIte,qCol,qRow]
    grind
  · simp [oddEntry,h,Ne.symm h,CharTwo.add_self_eq_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem change_q (p : ℕ) (l : Label) :
    qRow l p 0 + qRow l p 1 = 1 := by
  unfold qRow
  grind

theorem change_column (p : ι → ℕ) (D : Fin 8) (l : Label) (i : ι) :
    extended p D l i 0 + extended p D l i 1 =
      Pi.single none (1 : Bit) + Pi.single (some (some i)) 1 := by
  ext (_|_|j)
  · simp [extended, change_q]
  · simp [extended, CharTwo.add_self_eq_zero]
  · simp [extended, Pi.single_apply, change_old, eq_comm]

theorem old_success (p : ι → ℕ) (D : Fin 8) (l : Label) (h : delta D l = 1) :
    ∃ z, full p D l z := by
  simp only [full, h, ↓reduceIte]
  exact no_two (oddColumn p D l) (change_old p D l)

theorem diagonal_success (p : ι → ℕ) (D : Fin 8) (l : Label) (h : diagTwo p l = 1) :
    ∃ z, full p D l z := by
  by_cases he : delta D l = 1
  · exact old_success p D l he
  simp only [full, he, ↓reduceIte]
  apply with_two (extended p D l) (dyadic p D l) (change_old p D l)
    (LinearMap.proj (some none)) h
  intro i
  exact CharTwo.add_self_eq_zero (two (p i))

def total : (Option (Option ι) → Bit) →ₗ[Bit] Bit :=
  { toFun := fun v => ∑ i, v i
    map_add' := by intro v w; simp [Finset.sum_add_distrib]
    map_smul' := by intro a v; simp [mul_add,Finset.mul_sum] }

theorem total_success (p : ι → ℕ) (D : Fin 8) (l : Label)
    (h : total (dyadic p D l) = 1) : ∃ z, full p D l z := by
  by_cases he : delta D l = 1
  · exact old_success p D l he
  simp only [full, he, ↓reduceIte]
  apply with_two (extended p D l) (dyadic p D l) (change_old p D l) total h
  intro i
  rw [← map_add,change_column]
  simp [total, Pi.single_apply, CharTwo.add_self_eq_zero]

end TwistCompatibility.Elliptic.Redei
