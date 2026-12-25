module
public import RowCounts

@[expose] public section
namespace PrimeArcBounds

/-- The full-volume branch retains the original height, without replacing
it by total mass. The one-dimensional branch uses the weaker grid bound. -/
def Collision (u x t d p : ℝ) : Prop :=
  let z := 2-p
  ∃ k : ℝ, 0 ≤ k ∧ d+3-x ≤ 2*z+k ∧
    (k ≤ 2*p-z+t ∨ ∃ r : ℝ,
      (2*r = p-k ∧
        4-u ≤ 2*z+k+max (2*r) (x+r+t/2-d) + (x+r+t/2-d)) ∨
      (r = 1+p-z-k ∧
        4-u ≤ 2*z+k+max (2*r+t) (x+r+t-d) + (x+r+t-d)))

theorem rank_test {u x t d p : ℝ} (hu : 0 ≤ u) (h : Collision u x t d p) :
    1-x+d-t ≤ p ∨ p+t ≤ 2*(u+x+t-d) ∨ 1+t ≤ 3*(u+x+t-d) := by
  unfold Collision at h
  dsimp only at h
  obtain ⟨k,hk,hn,hv|⟨r,⟨hr,hc⟩|⟨hr,hc⟩⟩⟩ := h
  · left; linarith
  · right; left
    rcases le_total (2*r) (x+r+t/2-d) with hh|hh
    · rw [max_eq_right hh] at hc; linarith
    · rw [max_eq_left hh] at hc; linarith
  · right; right
    rcases le_total (2*r+t) (x+r+t-d) with hh|hh
    · rw [max_eq_right hh] at hc; linarith
    · rw [max_eq_left hh] at hc; linarith

theorem gap {u x p d : ℝ} (hu : 0 ≤ u) (h : Collision u x (8/35) d p)
    (hf : u+x+8/35-d ≤ 11/35) (hp : 2/5 < p) : 24/35+u ≤ p := by
  rcases rank_test hu h with h|h|h <;> linarith

theorem packing_range {x u d : ℝ} (hu : 0 ≤ u) (hf : u+x+8/35-d = 11/35)
    (hm : 1/4 ≤ x+u) (hp : Collision u x (8/35) d (4/5)) :
    u ≤ 4/35 ∧ 23/140 ≤ d := by
  have he := gap hu hp hf.le (by norm_num)
  constructor <;> linarith

theorem sampling {u x r d : ℝ} (hu : u ≤ 2/35)
    (hf : u+x+8/35-d = 11/35) (hd : d ≤ 8/35) (hr : 1-u ≤ r) :
    4/5 < r ∧ 8/5 < 2*r ∧ 1/35 ≤ 2/5-x-2*u ∧
    1+x-d = 38/35-u ∧ 1-x+d-8/35 = 24/35+u := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem graph_envelope {u v e p i l H z : ℝ} (hv : v ≤ u) (he : 0 ≤ e)
    (hp : 0 ≤ p) (hi : 0 ≤ i) (hl : l ≤ max 0 (4/35-u-2*v))
    (hh : H = 2*(u-e)+2*v-3*p-i+l)
    (hz : z ≤ 38/35-3*u+e+2*p+i+2*H) :
    (H ≤ 4*u ∧ z ≤ 38/35+5*u) ∨ (H ≤ u+4/35 ∧ z ≤ 46/35-u) := by
  rcases le_max_iff.mp hl with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem small_terms {u v e p i l H z r : ℝ} (hu : 0 ≤ u) (hc : u < 2/35)
    (h0 : 0 ≤ v) (hv : v ≤ u) (hp : 0 ≤ p) (hi : 0 ≤ i) (he : 0 ≤ e)
    (hl : l ≤ max 0 (4/35-u-2*v)) (hr : 1-u ≤ r)
    (env : (H ≤ 4*u ∧ z ≤ 38/35+5*u) ∨ (H ≤ u+4/35 ∧ z ≤ 46/35-u)) :
    v < 2/5-(u-e)+p ∧ v < 2/5-2*(u-e)+2*p+i-l ∧ H+v < 2/5 ∧
    z < 48/35 ∧ z+8/35 < 17/10 ∧ z-38/35 < 2/5 ∧
    2*H < 24/35+u ∧
    2*H+max (2*z-76/35) (z-r+8/35) < 24/35+u+2/5 := by
  have hm : l ≤ 4/35 := hl.trans (max_le (by norm_num) (by linarith))
  have hh : H ≤ 8/35 := by rcases env with ⟨a,_⟩|⟨a,_⟩ <;> linarith
  have hz : z < 48/35 := by rcases env with ⟨_,a⟩|⟨_,a⟩ <;> linarith
  refine ⟨by linarith,by linarith,by linarith,hz,by linarith,by linarith,by linarith,?_⟩
  rcases le_max_iff.mp (le_refl (max (2*z-76/35) (z-r+8/35))) with hq|hq
  all_goals rcases env with ⟨a,b⟩|⟨a,b⟩ <;> linarith

theorem central_threshold {u H z w r D R k j b f : ℝ} (hu : 0 ≤ u)
    (env : (H ≤ 4*u ∧ z ≤ 38/35+5*u) ∨ (H ≤ u+4/35 ∧ z ≤ 46/35-u))
    (hw : 38/35 ≤ w) (hw' : w ≤ z) (hr : r = max 0 (2*w-18/7))
    (deg : 4/5-H ≤ D) (rows : RowLayer D R r k j b f)
    (rot : Rotation D R b (2/5) (24/35+u) z w) : 2/35 ≤ u := by
  have a := rotated_choice rows rot (show 2*(2/5)-H ≤ D by linarith)
  by_contra! bad
  rcases env with ⟨h,z'⟩|⟨h,z'⟩ <;>
    rcases le_max_iff.mp hr.le with hr'|hr' <;>
    rcases a with a|a
  all_goals try linarith
  all_goals
    rcases le_max_iff.mp (le_refl (max 0 (3*(2/5:ℝ)-w))) with ht|ht <;> linarith

/-- The obstruction is in the relaxed inequalities at the onset of
full rank. No primality or existence statement about observations. -/
theorem central_witness :
    Collision (2/35) (9/35) (8/35) (8/35) (2/5) ∧
    Collision (2/35) (9/35) (8/35) (8/35) (4/5) ∧
    RowLayer (4/7) (12/35) (6/35) (2/5) (2/5) (6/35) (8/35) ∧
    Rotation (4/7) (12/35) (6/35) (2/5) (26/35) (48/35) (48/35) ∧
    (48/35:ℝ) = 38/35+5*(2/35) ∧ (8/35:ℝ) = 6*(2/5)-76/35 := by
  refine ⟨⟨0,?_,?_,Or.inr ⟨1/5,Or.inl ⟨?_,?_⟩⟩⟩,
    ⟨22/35,?_,?_,Or.inl ?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> norm_num

theorem cutoff {x u d : ℝ} (hf : u+x+8/35-d = 11/35)
    (hd : d ≤ 8/35) (hu : 2/35 ≤ u) :
    1/20 < u ∧ (3-x)/4 ≥ 24/35 ∧
    ((3-x)/4 = 24/35 → u = 2/35 ∧ d = 8/35 ∧ x = 9/35) := by
  refine ⟨by linarith,by linarith,fun h => ⟨?_,?_,?_⟩⟩ <;> linarith

/-- The two sides of a path can be sorted by lines simultaneously.
For a coplanar pair we allow the projected row to lose W/B' above
the original bandwidth. -/
theorem plane_margins {u v e p i l H z r : ℝ} (hu : 0 ≤ u) (hc : u < 9/155)
    (hv : v ≤ u) (hp : 0 ≤ p) (hi : 0 ≤ i) (he : 0 ≤ e)
    (hl : l ≤ max 0 (4/35-u-2*v)) (hr : 1-u ≤ r) (hv0 : 0 ≤ v)
    (env : (H ≤ 4*u ∧ z ≤ 38/35+5*u) ∨ (H ≤ u+4/35 ∧ z ≤ 46/35-u)) :
    v < 2/5-(u-e)+p ∧ v < 2/5-2*(u-e)+2*p+i-l ∧ H+v < 2/5 ∧
    z+8/35 < 17/10 ∧ z-6/5 < 2/5 ∧ z-2/5 < 48/35 ∧
    2*H+8/35+max 0 (z-48/35) < 24/35+u ∧
    2*H+max (2*z-76/35) (z-r+8/35) < 24/35+u+2/5 := by
  have hm : l ≤ 4/35 := hl.trans (max_le (by norm_num) (by linarith))
  have hh : H ≤ 36/155 := by rcases env with ⟨a,_⟩|⟨a,_⟩ <;> linarith
  have hz : z ≤ 1493/1085 := by rcases env with ⟨_,a⟩|⟨_,a⟩ <;> linarith
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · rcases le_max_iff.mp (le_refl (max 0 (z-48/35))) with h|h <;>
      rcases env with ⟨a,b⟩|⟨a,b⟩ <;> linarith
  · rcases le_max_iff.mp (le_refl (max (2*z-76/35) (z-r+8/35))) with h|h <;>
      rcases env with ⟨a,b⟩|⟨a,b⟩ <;> linarith

theorem plane_threshold {u H z w r D R k j b f b' f' : ℝ} (hu : 0 ≤ u)
    (env : (H ≤ 4*u ∧ z ≤ 38/35+5*u) ∨ (H ≤ u+4/35 ∧ z ≤ 46/35-u))
    (hw : 6/5 ≤ w) (hw' : w ≤ z) (hr : r = max 0 (2*w-18/7))
    (deg : 4/5-H ≤ D)
    (left : RowLayer D R r k j b f) (right : RowLayer D R r j k b' f')
    (rot : 2*D-R+8/5-z ≤ w-(24/35+u)+max 0 (w-48/35)+2*(8/5-w))
    (both : 2*D-R+8/5-z ≤ w-(24/35+u)+max 0 (w-48/35)+b+b') :
    9/155 ≤ u := by
  obtain ⟨hm,_,_,h₁⟩ := row_margins left
  have h₂ := (row_margins right).2.2.2
  have alt : R ≤ r ∨ (b ≤ r ∧ b' ≤ r) := or_and_left.mpr ⟨h₁,h₂⟩
  rcases env with ⟨h,hz⟩|⟨h,hz⟩ <;>
    rcases le_max_iff.mp hr.le with he|he <;>
    rcases le_max_iff.mp (le_refl (max 0 (w-48/35))) with ht|ht <;>
    rcases alt with a|⟨a,a'⟩ <;> linarith

theorem plane_witness :
    RowLayer (88/155) (56/155) (28/155) (12/31) (12/31) (28/155) (32/155) ∧
    (1493/1085:ℝ) = 38/35+5*(9/155) ∧ (28/155:ℝ) = 2*(1493/1085)-18/7 ∧
    (691/1085:ℝ) = 1493/1085-(24/35+9/155)+(1493/1085-48/35) ∧
    2*(88/155:ℝ)-56/155+8/5-1493/1085 = 691/1085+2*(28/155) ∧
    (28/155:ℝ) < 8/5-1493/1085 := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> norm_num

#print axioms rank_test
#print axioms gap
#print axioms packing_range
#print axioms sampling
#print axioms graph_envelope
#print axioms small_terms
#print axioms central_threshold
#print axioms central_witness
#print axioms cutoff
#print axioms plane_margins
#print axioms plane_threshold
#print axioms plane_witness
end PrimeArcBounds
