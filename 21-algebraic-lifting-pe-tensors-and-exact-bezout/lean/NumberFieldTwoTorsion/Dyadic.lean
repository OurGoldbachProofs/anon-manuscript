import NumberFieldTwoTorsion.Reciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsion
namespace Dyadic

/-- Four binary rows, with the first square class in the low nibble. -/
abbrev Plane := Nat × Nat × Nat × Nat

def span4 (p : Plane) : List Nat :=
  let (a,b,c,d) := p
  let two := [0,a,b,a ^^^ b]
  let three := two ++ two.map (· ^^^ c)
  three ++ three.map (· ^^^ d)

def counts (u : Plane) (menu : List Plane) : List Nat :=
  menu.map fun p => ((span4 p).filter fun x => (span4 u).contains x).length

def valid (p : Plane) : Bool :=
  (span4 p).all (· < 256) && (span4 p).eraseDups.length == 16

/-- The three nonzero diagonal pairs from the scalar span of -1 and 2. -/
def hits (p : Plane) : Bool :=
  [34,136,170].any fun x => (span4 p).contains x

def gauss : List Plane :=
  [(16,32,65,130),
  (16,33,64,132),
  (1,2,16,32),
  (1,2,16,32),
  (1,16,36,64),
  (1,16,36,64),
  (1,16,38,70),
  (1,16,38,70)]

def eisenstein : List Plane :=
  [(1,2,16,32),
  (1,2,16,32),
  (1,2,16,32),
  (1,2,16,32),
  (1,16,36,70),
  (1,16,36,70),
  (1,16,38,66),
  (1,16,38,66)]

def inert : List Plane :=
  [(2,4,16,128),
  (2,4,16,129),
  (16,34,68,128),
  (16,34,68,129),
  (16,39,66,134),
  (16,39,66,135),
  (16,37,71,132),
  (16,37,71,133)]

def diagonalCases : List Plane :=
  [(1,16,34,68),
  (2,17,32,136),
  (3,17,33,204),
  (4,17,98,136),
  (5,17,99,170),
  (6,17,66,136),
  (7,17,67,170),
  (8,34,68,128),
  (9,34,68,144),
  (10,34,85,130),
  (11,34,85,146),
  (12,51,85,132),
  (13,51,85,148),
  (14,51,68,134),
  (15,51,68,150),
  (17,34,68,136),
  (17,36,68,136),
  (17,37,68,143),
  (17,38,64,136),
  (17,39,65,141),
  (28,47,73,133),
  (29,46,72,136),
  (30,45,68,135),
  (31,44,68,136)]

set_option maxHeartbeats 1000000 in
theorem independent :
    (gauss ++ eisenstein ++ inert ++ diagonalCases).all valid = true := by
  decide +kernel

/-- Exact sizes of the intersections with the two copies of the scalar plane. -/
theorem even_gaussian :
    counts (2,8,32,128) gauss = [4,1,4,4,1,1,1,1] := by
  decide +kernel

theorem even_eisenstein :
    counts (2,8,32,128) eisenstein = [4,4,4,4,1,1,1,1] := by
  decide +kernel

theorem sharp_inert :
    counts (2,8,32,128) inert = [4,2,4,2,1,2,1,2] := by
  decide +kernel

theorem diagonal_hits (p : Plane) (hp : p ∈ diagonalCases) :
    ∃ x ∈ [34,136,170], x ∈ span4 p := by
  have hall : diagonalCases.all hits = true := by decide +kernel
  have h := List.all_eq_true.mp hall p hp
  simpa only [hits, List.any_eq_true, List.contains_iff_mem] using h

end Dyadic

noncomputable section
open Module LinearMap
variable {g s : ℕ} {X : Type} [AddCommGroup X] [Module Bit X] [FiniteDimensional Bit X]

/-- One forced vector per dyadic place, restricted by s scalar sign conditions. -/
theorem diagonal_obstruction (signs : (Fin g → Bit) →ₗ[Bit] (Fin s → Bit))
    (f : (Fin g → Bit) →ₗ[Bit] X) (hf : Function.Injective f)
    (S : Submodule Bit X) (h : ∀ x, signs x = 0 → f x ∈ S) :
    g ≤ finrank Bit S + s := by
  have hj : Function.Injective (f.domRestrict (ker signs)) := by
    intro x y he
    exact Subtype.ext (hf he)
  have hl : range (f.domRestrict (ker signs)) ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact h x x.property
  have hm := Submodule.finrank_mono hl
  rw [finrank_range_of_inj hj] at hm
  have hd := signs.finrank_range_add_finrank_ker
  have hr := (range signs).finrank_le
  simp only [finrank_pi, Fintype.card_fin] at hd hr
  omega

end
end NumberFieldTwoTorsion
