import TwistCompatibility.Genus2.Curves.LocalBasis

namespace TwistCompatibility.Genus2.Curves

open Module

noncomputable section

def nullity (n : ℕ) (l : List ℕ) :=
  finrank (ZMod 2) (LinearMap.ker (matrix n l).mulVecLin)

/-- At a fresh prime the old-place matrix has exactly twenty columns in these four cases. -/
def reduced (E : Curve) (table : List Chart) (z : ℕ) :=
  nullity 20 (binaryRows E table z)

/-- When no fresh prime is removed the kernel includes the torsion contribution. -/
def unreduced (E : Curve) (table : List Chart) (d : ℤ) :=
  nullity (4*(E.old.length+2)) (rows E.old table fun p => scalar p d)

def oldList (E : Curve) (table : List Chart) : List ℕ :=
  (2 :: E.old).flatMap fun (p : ℕ) =>
    [unreduced E table p - 4, unreduced E table (- (p : ℤ)) - 4]

theorem whole_eq {E : Curve} {l : List Chart} {d : ℤ}
    (h : wholeCheck E l d = true) : unreduced E l d = whole E l d + 4 := by
  simp only [wholeCheck, Bool.and_eq_true, bounded_spec, decide_eq_true_eq] at h
  unfold unreduced nullity whole
  rw [← nullity_eq _ _ h.1.2]
  omega

theorem exceptional_eq {E : Curve} {l : List Chart} (h : validated E l = true) :
    oldList E l = exceptions E l := by
  simp only [validated, Bool.and_eq_true, List.all_eq_true] at h
  rw [oldList, exceptions, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro p hp
  have ht := h.2 p (List.mem_cons_of_mem _ hp)
  change wholeCheck E l (p : ℤ) = true ∧ wholeCheck E l (-(p : ℤ)) = true at ht
  simp [whole_eq ht.1, whole_eq ht.2]

theorem reduced_eq {E : Curve} {l : List Chart} (h : validated E l = true) {z : ℕ}
    (hz : z < 64) : reduced E l z = excess E l z := by
  simp only [validated, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have hb := bounded_spec.mp (h.1.2 z (List.mem_range.mpr hz)).2
  unfold reduced nullity excess
  rw [← nullity_eq _ _ hb, h.1.1.1.2]

theorem exact_census {E : Curve} {l : List Chart} (h : validated E l = true) :
    (List.range 64).map (reduced E l) = census E l := by
  have hl := h
  simp only [validated, Bool.and_eq_true, beq_iff_eq] at hl
  rw [census, hl.1.1.1.2]
  apply List.map_congr_left
  intro z hz
  exact reduced_eq h (List.mem_range.mp hz)

theorem least_of_table {E : Curve} {l : List Chart} {v : List ℕ}
    (h : (List.range 64).map (reduced E l) = v)
    (hm : 2 ∈ v) (hs : v.all (· ≥ 2) = true) :
    IsLeast (Set.range fun u : Key => reduced E l (index u)) 2 := by
  subst v
  constructor
  · obtain ⟨z, hz, hz'⟩ := List.mem_map.mp hm
    exact ⟨unpack z, by dsimp only; rw [key_index z (List.mem_range.mp hz), hz']⟩
  · rintro _ ⟨u, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hs _
      (List.mem_map_of_mem (List.mem_range.mpr (index_key u).1)))

/-- The exact rank table includes signs and all independent unit classes. -/
structure DescentResult (E : Curve) (l : List Chart) (v exc : List ℕ) : Prop where
  localBases : ∀ c ∈ l, LocalBasis E c
  ranks : (List.range 64).map (reduced E l) = v
  old : oldList E l = exc
  minimum : IsLeast (Set.range fun u : Key => reduced E l (index u)) 2

theorem of_checks {E : Curve} {l : List Chart} {v exc : List ℕ}
    (hc : cover E l = true) (hv : validated E l = true)
    (he : census E l = v) (hx : exceptions E l = exc)
    (hm : 2 ∈ v) (hs : v.all (· ≥ 2) = true) : DescentResult E l v exc := by
  have hr := (exact_census hv).trans he
  exact ⟨fun _ hl => local_basis hc hv hl, hr, (exceptional_eq hv).trans hx,
    least_of_table hr hm hs⟩

namespace CurveH

theorem descent : DescentResult model charts values [3,3,3,3,2,2,2,2,2,2] :=
  of_checks charts_valid verified all_rows exceptional distribution.2.1 distribution.2.2.1

theorem signed_units : unreduced model charts 1 = 6 ∧ unreduced model charts (-1) = 6 := by
  have h := verified
  simp only [validated, Bool.and_eq_true, List.all_eq_true] at h
  have hu := h.2 1 (List.mem_cons_self)
  change wholeCheck model charts 1 = true ∧ wholeCheck model charts (-1) = true at hu
  have hr := unit_twists
  simp only [List.cons.injEq, and_true] at hr
  rw [whole_eq hu.1, whole_eq hu.2]
  simp [hr]

end CurveH

namespace CurveD

theorem descent : DescentResult model charts values [2,2,3,3,5,5,4,4] :=
  of_checks charts_valid verified all_rows exceptional distribution.2.1 distribution.2.2.1

end CurveD

namespace CurveF

theorem descent : DescentResult model charts values [3,4,4,3,4,2,3,2] :=
  of_checks charts_valid verified all_rows exceptional distribution.2.1 distribution.2.2.1

end CurveF

namespace CurveG

theorem descent : DescentResult model charts values [4,4,4,4,3,3,2,2] :=
  of_checks charts_valid verified all_rows exceptional distribution.2.1 distribution.2.2.1

end CurveG

end
end TwistCompatibility.Genus2.Curves
