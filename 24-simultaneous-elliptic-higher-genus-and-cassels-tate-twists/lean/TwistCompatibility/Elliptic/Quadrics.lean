import TwistCompatibility.Elliptic.Support

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Upstream.Frequency (coef sqpart quad roots)
open scoped Classical
open Matrix
variable {K : Type} [Field K] [CharP K 2] [Fintype K] {k n : ℕ}
    (P : Ports K n) (D : Data K k) (f : Fin k → K) (S : Finset (Fin k))

def linearPart (a : Fin 2) (i : Fin k) :=
  (roots (fun j => D.e j * D.C j (Pi.single a 1) 0 * D.C j (Pi.single a 1) 1)).choose i +
    (D.s i * coef D i a + D.e i * D.C i (Pi.single a 1) 1)

theorem linearSquare (i : Fin k) (a : Fin 2) (x z : K) :
    (linearPart D a i * x + coef D i a * z)^2 = sqpart D i a x z := by
  let u (j : Fin k) := D.e j * D.C j (Pi.single a 1) 0 * D.C j (Pi.single a 1) 1
  have h := (roots u).choose_spec i
  rw [linearPart, add_mul, add_pow_char, add_pow_char, mul_pow, h, sqpart, add_pow_char]
  unfold u
  ring

def sqMatrix (a : Fin 2) : Matrix ↥S ↥S K :=
  diagonal (fun i : ↥S => linearPart D a i) +
  diagonal (fun i : ↥S => coef D i a) * D.W.submatrix Subtype.val Subtype.val

theorem sqLower (h : Normal D) (a : Fin 2) (i j : ↥S)
    (hi : D.e i = 0) (hj : D.e j = 0) : sqMatrix D S a i j = 0 := by
  have r := (roots (fun b => D.e b * D.C b (Pi.single a 1) 0 *
    D.C b (Pi.single a 1) 1)).choose_spec i
  rw [hi,zero_mul,zero_mul] at r
  simp [sqMatrix, diagonal_apply, linearPart, sq_eq_zero_iff.mp r, h.1, h.2 _ _ hi hj, hi]

def offset (p : Fin n → K) (i : Fin k) := D.e i • P.h p + f i • P.c p

variable {P D f S}

def Frame.system (B : P.Frame D f S) (h : Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1)
    (p : Fin n → K) : Phase.System ↥S (Fin B.o) K where
  W := D.W.submatrix Subtype.val Subtype.val
  R := B.R
  e i := D.e i
  c i := P.offset D f p i 0
  d i := P.offset D f p i 1
  a j := B.target p j 0
  b j := B.target p j 1
  X := sqMatrix D S 0
  Y := sqMatrix D S 1
  u i := (coef D i 0 * P.offset D f p i 0)^2 + (coef D i 1 * P.offset D f p i 1)^2
  independent := B.indep
  binary i := he i
  lower i j := h.2 i j
  lowerX := sqLower D S h 0
  lowerY := sqLower D S h 1

def pack (S : Finset (Fin k)) (v : Fin k → V K) : (↥S → K) × (↥S → K) :=
  (fun i => v i 0, fun i => v i 1)

omit [CharP K 2] [Fintype K] in
theorem pack_inj {v w : Fin k → V K} (hv : Supported S v) (hw : Supported S w)
    (h : pack S v = pack S w) : v = w := by
  ext i j
  by_cases hi : i ∈ S
  · fin_cases j
    · exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩
    exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
  rw [hv i hi, hw i hi]

def Locus (P : Ports K n) (D : Data K k) (f : Fin k → K)
    (S : Finset (Fin k)) (p : Fin n → K) (v : Fin k → V K) :=
  Supported S v ∧ P.output D f p v ∧ ∀ i ∈ S,
    quadric (D.s i) (D.e i) (D.C i (v i)) (D.C i (P.input D f p v i)) = 0 ∧
    (D.e i = 0 → P.input D f p v i ≠ 0)

theorem toSystem (B : P.Frame D f S) (h : Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1)
    {p : Fin n → K} {v : Fin k → V K} (hv : P.Locus D f S p v) :
    (B.system h he p).good (pack S v) := by
  have ho := (B.covers p v hv.1 hv.2.1).2
  let W := D.W.submatrix (Subtype.val : ↥S → Fin k) (Subtype.val : ↥S → Fin k)
  let x := (pack S v).1
  let y := (pack S v).2
  have u (i : ↥S) (a : Fin 2) :
      P.input D f p v i a = (W *ᵥ (fun j : ↥S => v j a)) i + P.offset D f p i a := by
    rw [input, add_assoc, Pi.add_apply, restrict_row S _ hv.1]
    rfl
  refine ⟨ho 0,ho 1,?_,?_⟩
  · intro i hi
    change (W *ᵥ x) i + P.offset D f p i 0 ≠ 0 ∨ (W *ᵥ y) i + P.offset D f p i 1 ≠ 0
    by_contra! hz
    apply (hv.2.2 i i.property).2 hi
    ext a
    rw [u]
    fin_cases a
    · exact hz.1
    exact hz.2
  funext i
  have e := quad D i (v i) (P.input D f p v i) (x i) (y i) ((W *ᵥ x) i)
    ((W *ᵥ y) i) (P.offset D f p i 0) (P.offset D f p i 1) rfl rfl (u i 0) (u i 1)
  have sq (a : Fin 2) (z : ↥S → K) :
      ((sqMatrix D S a *ᵥ z) i)^2 = sqpart D i a (z i) ((W *ᵥ z) i) := by
    rw [sqMatrix, add_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal,
      mulVec_diagonal, linearSquare]
  change x i * ((W *ᵥ y) i + P.offset D f p i 1) + y i * ((W *ᵥ x) i + P.offset D f p i 0) +
    D.e i * x i * y i + ((sqMatrix D S 0 *ᵥ x) i)^2 + ((sqMatrix D S 1 *ᵥ y) i)^2 +
    ((coef D i 0 * P.offset D f p i 0)^2 + (coef D i 1 * P.offset D f p i 1)^2) = 0
  rw [sq, sq, ← add_assoc, ← e]
  exact (hv.2.2 i i.property).1

end TwistCompatibility.Elliptic.Ports
