module
public import Determinants

@[expose] public section
namespace PrimeArcBounds

/-- All quantities are logarithmic exponents. At a fixed middle vertex
the row layer has size R. Its two sets of edges have exponents k and j.
A used line has f edges in the first set and there are b such lines per row. -/
structure RowLayer (D R r k j b f : ℝ) : Prop where
  paths : 2*D ≤ R+k+j
  left : R+k ≤ D+r
  right : R+j ≤ D+r
  split : k = b+f
  pairs : 2*(R+b) ≤ D-f+max (R+b) (2*R)

theorem row_margins {D R r k j b f : ℝ} (h : RowLayer D R r k j b f) :
    R ≤ 2*r ∧ D-r ≤ k ∧ D-r ≤ j ∧ (R ≤ r ∨ b ≤ r) := by
  obtain ⟨hp,hl,hr,hs,hc⟩ := h
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rcases le_max_iff.mp (sub_le_iff_le_add'.mpr hc) with a|a
  · left; linarith
  · right; linarith

theorem row_equalities {D R r k j b f : ℝ} (h : RowLayer D R r k j b f)
    (hr : 2*r ≤ R) : R = 2*r ∧ k = D-r ∧ j = D-r := by
  obtain ⟨hp,hl,hh,_⟩ := h
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- Two forms of the rotation bound. The second fixes the denominator
label in the first rotated path. -/
structure Rotation (D R b a g z w : ℝ) : Prop where
  allPairs : 2*D-R+(4*a-z) ≤ w-g+2*(4*a-w)
  oneLabel : 2*D-R+(4*a-z) ≤ w-g+(4*a-w)+b+max 0 (3*a-w)

theorem rotated_choice {D R r k j b f a H g z w : ℝ}
    (h : RowLayer D R r k j b f) (rot : Rotation D R b a g z w)
    (deg : 2*a-H ≤ D) :
    0 ≤ 2*H-g+z-w+r ∨ 0 ≤ 2*H-g+z-w+3*r-(4*a-w)+max 0 (3*a-w) := by
  obtain ⟨hr,_,_,hd|hd⟩ := row_margins h
  · left; linarith [rot.allPairs]
  · right; linarith [rot.oneLabel]

theorem forced_lines {D R k j b f : ℝ}
    (h : RowLayer D R (1/5) k j b f) (deg : 3/5 ≤ D)
    (rot : Rotation D R b (2/5) (4/5) (3/2) (3/2)) :
    D = 3/5 ∧ R = 2/5 ∧ k = 2/5 ∧ j = 2/5 ∧
    1/10 ≤ b ∧ b ≤ 1/5 ∧ 1/5 ≤ f ∧ f ≤ 3/10 := by
  obtain ⟨hr,_,_,hh⟩ := row_margins h
  have hi := rot.oneLabel
  norm_num at hi
  have eq : 2*(1/5:ℝ) ≤ R := by linarith [rot.allPairs]
  obtain ⟨_,hk,hj⟩ := row_equalities h eq
  have hb : b ≤ 1/5 := hh.resolve_left (by linarith)
  have hl := rot.allPairs
  have hs := h.split
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Project all graphs at one denominator. If the mean degree exceeds
one fixed-label cost, the primitive two-step bound applies. -/
theorem projected_paths {a w g e n : ℝ}
    (hs : n ≤ w-g)
    (paths : e ≤ n+a ∨ 2*e-n ≤ 2*n+(4*a-w)) :
    e ≤ w-g+max a (2*a-g/2) := by
  rcases paths with h|h
  · linarith [le_max_left a (2*a-g/2)]
  · linarith [le_max_right a (2*a-g/2)]

/-- The off-diagonal residue budget charges each nonzero difference
only for its divisors. -/
theorem spectral_rows {count n w e m : ℝ}
    (h : count+n+2*m-4*e ≤ w+max (count+m) (2*m)) :
    n ≤ w+4*e-m ∨ count+n ≤ w+4*e := by
  rcases le_total (count+m) (2*m) with h'|h'
  · rw [max_eq_right h'] at h; right; linarith
  · rw [max_eq_left h'] at h; left; linarith

theorem critical_count {graphs size deg rows n w e m : ℝ}
    (hg : 4/5 ≤ graphs) (hs : 11/10 ≤ size) (hd : 3/5 ≤ deg)
    (hn : 7/10 ≤ n) (hw : w = 3/2) (he : e = 3/40) (hm : m = 23/20)
    (pack : graphs+size+2*deg ≤ rows+n+11/10+1/10)
    (cost : rows+n+2*m-4*e ≤ w+max (rows+m) (2*m)) : False := by
  rcases spectral_rows cost with h|h <;> linarith

#print axioms row_margins
#print axioms row_equalities
#print axioms rotated_choice
#print axioms forced_lines
#print axioms projected_paths
#print axioms spectral_rows
#print axioms critical_count
end PrimeArcBounds
