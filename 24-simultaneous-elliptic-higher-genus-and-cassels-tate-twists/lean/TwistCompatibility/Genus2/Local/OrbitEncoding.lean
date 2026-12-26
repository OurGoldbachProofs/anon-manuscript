import TwistCompatibility.Genus2.Local.OrbitCongruence

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

def form (x : ℕ) : Mat := matrix 4 (background x)

def space := (List.range 1024).map form

theorem form_symm (x : ℕ) (hx : x < 1024) : (form x).IsSymm := by
  rw [show form x = decodeMatrix ⟨x,hx⟩ from as_rows ⟨x,hx⟩]
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem form_injective {x y : ℕ} (hx : x < 1024) (hy : y < 1024) (h : form x = form y) :
    x = y := by
  have ht := (all_symmetric (form y)).mp (form_symm y hy)
  exact congrArg Fin.val (ht.unique (y₁ := ⟨x,hx⟩) (y₂ := ⟨y,hy⟩) h rfl)

theorem space_nodup : space.Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro x hx y hy
  exact form_injective (List.mem_range.mp hx) (List.mem_range.mp hy)

theorem mem_space (A : Mat) : A ∈ space ↔ A.IsSymm := by
  simp only [space,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact form_symm x hx
  · intro h
    obtain ⟨z,hz,_⟩ := (all_symmetric A).mp h
    exact ⟨z.val,z.isLt,hz⟩

theorem space_length : space.length = 1024 := by simp [space]

/-- Four columns, least significant bit first in each column. -/
abbrev Words := ℕ × ℕ × ℕ × ℕ

def cols (a : Words) : Mat :=
  Matrix.of fun i j => bits 4 (![a.1,a.2.1,a.2.2.1,a.2.2.2] j) i

def unpackCols (x : ℕ) : Words :=
  (x &&& 15, (x >>> 4) &&& 15, (x >>> 8) &&& 15, (x >>> 12) &&& 15)

def fromCode (x : ℕ) : Words :=
  let l := background x
  (l[0]!,l[1]!,l[2]!,l[3]!)

theorem cols_form (x : ℕ) (hx : x < 1024) : cols (fromCode x) = form x := by
  ext i j
  rw [←(form_symm x hx).apply i j]
  fin_cases j <;> rfl

def act (a : Words) (x : ℕ) : ℕ :=
  (if x.testBit 0 then a.1 else 0) ^^^
  ((if x.testBit 1 then a.2.1 else 0) ^^^
  ((if x.testBit 2 then a.2.2.1 else 0) ^^^
   (if x.testBit 3 then a.2.2.2 else 0)))

def prod (a b : Words) : Words :=
  (act a b.1,act a b.2.1,act a b.2.2.1,act a b.2.2.2)

theorem act_bits (a : Words) (x : ℕ) (i : Fin 4) :
    bits 4 (act a x) i = ∑ k, cols a i k * bits 4 x k := by
  have hi (y j : ℕ) : bits 4 (if x.testBit j then y else 0) i =
      bits 4 y i * (if x.testBit j then 1 else 0) := by
    split <;> simp [bits]
  simp only [act,bits_xor,Pi.add_apply,hi,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  rfl

theorem cols_prod (a b : Words) : cols (prod a b) = cols a * cols b := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases j
  · exact act_bits a b.1 i
  · exact act_bits a b.2.1 i
  · exact act_bits a b.2.2.1 i
  · exact act_bits a b.2.2.2 i

def rowAt (a : Words) (i : ℕ) : ℕ :=
  (a.1 >>> i &&& 1) ||| ((a.2.1 >>> i &&& 1) <<< 1) |||
  ((a.2.2.1 >>> i &&& 1) <<< 2) ||| ((a.2.2.2 >>> i &&& 1) <<< 3)

def swapAxes (a : Words) : Words := (rowAt a 0,rowAt a 1,rowAt a 2,rowAt a 3)

theorem cols_swap (a : Words) : cols (swapAxes a) = (cols a)ᵀ := by
  have hr (i j : Fin 4) : (rowAt a j.val).testBit i.val =
      (![a.1,a.2.1,a.2.2.1,a.2.2.2] i).testBit j.val := by
    fin_cases i <;> simp +ground [rowAt,Nat.testBit_or,Nat.testBit_and,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight,-Nat.testBit_zero,-Nat.and_one_is_mod]
  ext i j
  have ht := congrArg (fun b : Bool => if b then (1:𝔹) else 0) (hr i j)
  fin_cases j <;> exact ht

def rotate (p a : Words) := prod (prod (swapAxes p) a) p

theorem cols_rotate (p a : Words) : cols (rotate p a) = pull (cols p) (cols a) := by
  rw [rotate,cols_prod,cols_prod,cols_swap]
  rfl

def wJ : Words := (14,13,11,7)

theorem cols_J : cols wJ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

def reps : List ℕ := [0,1,2,3,6,7,20,21,40,41,42,43,145,152,366,367]

theorem reps_bounded : ∀ r ∈ reps, r < 1024 := by decide +kernel

/-- The low ten bits are the address, followed by its representative and a symplectic basis. -/
def address (t : ℕ) := t &&& 1023
def label (t : ℕ) := t >>> 10 &&& 1023

def valid (t : ℕ) : Bool :=
  let p := unpackCols (t >>> 20)
  reps.contains (label t) && rotate p wJ == wJ &&
    rotate p (fromCode (label t)) == fromCode (address t)

theorem valid_sound {t : ℕ} (h : valid t = true) (hx : address t < 1024) :
    label t ∈ reps ∧ Congruent (form (label t)) (form (address t)) := by
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  refine ⟨h.1.1,cols (unpackCols (t >>> 20)),?_,?_⟩
  · have he := congrArg cols h.1.2
    rw [cols_rotate,cols_J] at he
    exact he
  · have he := congrArg cols h.2
    rwa [cols_rotate,cols_form _ (reps_bounded _ h.1.1),cols_form _ hx] at he


end TwistCompatibility.Genus2.Local.Orbit
