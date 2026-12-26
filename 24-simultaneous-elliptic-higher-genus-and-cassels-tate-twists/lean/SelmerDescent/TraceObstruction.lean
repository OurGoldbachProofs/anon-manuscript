import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.TraceObstruction

/-- Three blocks of ten bits record the square classes in the basis (5, -1, 2).
The eleventh root coordinate is redundant. -/
abbrev Column := BitVec 30

def test (x : Column) : Bool :=
  x.getLsbD 11 ^^ x.getLsbD 24 ^^ x.getLsbD 27 ^^ x.getLsbD 28 ^^ x.getLsbD 29

lemma linear (x y : Column) : test (x ^^^ y) = (test x ^^ test y) := by
  simp only [test, BitVec.getLsbD_xor]
  simp only [Bool.xor_assoc, Bool.xor_left_comm]

def addColumns : List Column → Column
  | [] => 0
  | x :: t => x ^^^ addColumns t

lemma vanishing (xs : List Column) (h : ∀ x ∈ xs, test x = false) :
    test (addColumns xs) = false := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [addColumns, linear, h _ (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- The finite input is the union over the base and all seven quadratic fields. -/
def columns : List Column :=
  [0x0, 0xc, 0x10, 0xa0, 0x140, 0x201, 0x3fd, 0x3156,
   0x315a, 0x32a7, 0x32ab, 0x42e1, 0x43a1, 0x28171, 0x28370,
   0x2f077, 0x2f127, 0x2f2d6, 0x2f386, 0x502e1, 0x502f1, 0x7b0db,
   0x7b18b, 0x7b27a, 0x7b32a, 0x80770, 0x807d0, 0x8746b, 0x8753b,
   0x876ca, 0x8779a, 0xd34c7, 0xd3597, 0xd3666, 0xd3736, 0xff556,
   0xff55a, 0x1cc1c8d, 0x1cc1dcd, 0x1cc5e7c, 0x1cc5f3c, 0xac8e8c7,
   0xac8eac6, 0xaca6916, 0xaca6b17, 0x14c39b80, 0x14c39b90,
   0x14c69821, 0x14c69831, 0x20d72c7b, 0x20d72cdb, 0x20df290a,
   0x20df29aa, 0x3f1571e6, 0x3f1571ea, 0x3f1a8741, 0x3f1a874d]

def cubic : Column := 0xcd6f66

lemma finite_test : columns.length = 57 ∧ columns.all (fun x => !test x) = true ∧
    test cubic = true := by decide

/-- Arbitrary choices with repetition include all linear combinations in characteristic two. -/
theorem exclusion (xs : List Column) (h : ∀ x ∈ xs, x ∈ columns) :
    addColumns xs ≠ cubic := by
  have e := vanishing xs (fun x hx => by simpa using
    (List.all_eq_true.mp finite_test.2.1 x (h x hx)))
  intro eq
  rw [eq, finite_test.2.2] at e
  contradiction

end SelmerDescent.TraceObstruction
