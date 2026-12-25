import TwistCompatibility.Genus2.Local.StarPoints

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module Family
local notation "𝔹" => ZMod 2

variable {K : Type} [Field K] {s : Symbols K} {C : RootChart s} {D : K}

/-- A list of closed points with odd multiplicity. In the quintic model
the pole compensates the degree. -/
structure Cycle {K : Type} [Field K] {s : Symbols K} (C : RootChart s) (D : K) where
  points : List (Closed C D)
  balance : C.pole = false → (points.map (fun P => (P.F.e : 𝔹) * P.F.f)).sum = 0

def Cycle.transfer (hd : D ≠ 0) (hu : s.ord D = 0) (X : Cycle C D) :
    Divisor C.I C.n C.units (s.sign D) where
  terms := X.points.map (fun P => (P.affine hd hu).profile)
  pole := C.pole
  single := C.single
  even := by
    intro hp
    rw [Point.degree,List.map_map]
    exact X.balance hp

/-- Transfer by the factor-wise norm in valuation and unit coordinates.
The normalization at exterior points is justified by Affine.profile_faithful. -/
def descent (hd : D ≠ 0) (hu : s.ord D = 0) (X : Cycle C D) : H :=
  (X.transfer hd hu).image

def columns (C : RootChart s) (hd : D ≠ 0) (hu : s.ord D = 0) : Submodule 𝔹 H :=
  Submodule.span 𝔹 (Set.range (torsion (depthBits C.I C.n) C.units 0 (s.sign D)) ∪
    Set.range (descent (C := C) hd hu))

theorem columns_le (C : RootChart s) (hd : D ≠ 0) (hu : s.ord D = 0) :
    columns C hd hu ≤ image C.I C.n C.units 0 (s.sign D) := by
  apply Submodule.span_le.mpr
  rintro _ (⟨x,rfl⟩|⟨X,rfl⟩)
  · exact Submodule.mem_sup_left ⟨x,rfl⟩
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨rfl,X.transfer hd hu,rfl⟩)

theorem columns_exact (C : RootChart s) (hd : D ≠ 0) (hu : s.ord D = 0)
    (dim : finrank 𝔹 (columns C hd hu) = 4) :
    columns C hd hu = image C.I C.n C.units 0 (s.sign D) :=
  Submodule.eq_of_le_of_finrank_eq (columns_le C hd hu)
    (dim.trans (image_dimension C.root_reversed C.root_collision C.active _ _).symm)

theorem columns_equations (C : RootChart s) (hd : D ≠ 0) (hu : s.ord D = 0)
    (dim : finrank 𝔹 (columns C hd hu) = 4) (v u : V) :
    (v,u) ∈ columns C hd hu ↔ ∃ x ∈ supported C.I, combine x = v ∧
      conditions C.I (depthBits C.I C.n) (splitting C.units (s.sign D)) 0 x u := by
  rw [columns_exact C hd hu dim]
  have he := image_unit C.root_reversed C.root_collision C.active (s.sign D) 0
  rw [add_zero] at he
  rw [he,unit_equations _ _ _ _ (supported_depth _ _)]

end TwistCompatibility.Genus2.Local.Star
