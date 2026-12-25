module
public import RowCounts

@[expose] public section
namespace PrimeArcBounds

/-- η is the displacement of the strip exponent from one fifth.
δ measures the distance from the fourth-moment prediction in Q units. -/
structure Strip (η δ u s e a : ℝ) : Prop where
  base : 0 ≤ η
  limit : η ≤ 1/100
  gain : 31*δ+2*η < 1/20
  low : 0 ≤ δ
  mass : 0 ≤ u
  occupied : u ≤ 1/20+δ
  moment : 1/4 ≤ s
  volume : s ≤ 1/4+δ
  weighted : u+2*e ≤ 1/5+η
  small : 2/5-η/2 ≤ a
  big : a ≤ 2/5+2*η

theorem initial_layer {n x u e η δ : ℝ} (hn : n = 1+x-u)
    (vol : n ≤ 2-(23/20+2*η-δ)+4*e)
    (mom : n+2*(3-x)-2 ≤ 19/4)
    (req : 2-(1/5+η) ≤ n+3-x-2-2*e) :
    1/4 ≤ x+u ∧ x+u ≤ 1/4+δ ∧ u+2*e ≤ 1/5+η ∧ 0 ≤ δ := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem delete_row {p u e η δ : ℝ} (hw : u+2*e ≤ 1/5+η)
    (lo : 2/5+2*η < p) (hi : p < 3/4-δ+u) :
    4*e+p-(23/20+2*η-δ) < -u ∧ 2*e-p/2 < -u := by
  constructor <;> linarith

theorem five_slots {η δ u j a : ℝ}
    (pair : 3/4-δ+u ≤ 4/5)
    (total : 2 ≤ 5*a+j) (gap : a+j ≤ 2/5+2*η) :
    u ≤ 1/20+δ ∧ 2/5-η/2 ≤ a := by
  constructor <;> linarith

theorem analytic_margins {η δ u s e a r : ℝ} (h : Strip η δ u s e a)
    (hr : 1-u ≤ r) (hr' : r ≤ 1) :
    2*a < r ∧ 2*(r-a) < 2-a ∧ 2-a < 2*r ∧ 0 < a-(s-u)-2*u ∧
    2*(2-(1/5+η))+(23/20+2*η-δ) > 47/10 ∧ 13/10 < (3-(s-u))/2 := by
  obtain ⟨_,hi,hg,_,hu,hc,_,hs,_,hl,ha⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- π and ξ record support losses. c is the exponent for the total number
of vertices before selecting a graph. G counts graphs, V counts vertices
per graph and d measures their average degree. -/
structure Rectangle (u s a v t π ξ l H c G V d z : ℝ) : Prop where
  pos : 0 ≤ v
  thin : v ≤ u
  loss : 0 ≤ t
  primes : 0 ≤ π
  relation : 0 ≤ ξ
  zero : l ≤ max 0 (s-1+2*a-u-2*v)
  degree : H = 2*(u-t)+2*v-3*π-ξ+l
  total : c = 1+s-3*u+t
  bound : V ≤ c+2*π+ξ
  count : G+V ≤ c+2*a
  edges : c+4*a-H ≤ G+V+d
  paths : z ≤ V+4*a-2*d

theorem basic_degree {u s a v t π ξ l H c G V d z : ℝ}
    (p : Rectangle u s a v t π ξ l H c G V d z) :
    2*a-H ≤ d ∧ z ≤ c+2*π+ξ+2*H := by
  constructor <;> linarith [p.edges,p.count,p.paths,p.bound]

theorem uniform_bounds {η δ u s e a v t π ξ l H c G V d z : ℝ}
    (h : Strip η δ u s e a) (p : Rectangle u s a v t π ξ l H c G V d z) :
    H+v < a ∧ v < a-2*(u-t)+2*π+ξ-l ∧ v < a-(u-t)+π ∧
    H ≤ 32/155 ∧ z ≤ 234/155 ∧
    H+π/2+ξ/4 ≤ max (4*u) (u+3/32) := by
  obtain ⟨_,hi,hg,_,hu,hc,_,hs,_,hl,ha⟩ := h
  have hz := (basic_degree p).2
  obtain ⟨hv,hv',ht,hp,hx,hlam,hd,hc',_⟩ := p
  rcases le_max_iff.mp hlam with he|he
  · refine ⟨?_,?_,?_,?_,?_,le_trans ?_ (le_max_left _ _)⟩ <;> linarith
  · refine ⟨?_,?_,?_,?_,?_,le_trans ?_ (le_max_right _ _)⟩ <;> linarith

theorem remove_rows {η δ u s e a H r z : ℝ}
    (h : Strip η δ u s e a) (hh : H ≤ 32/155)
    (hz : z ≤ 234/155) (hr : 1-u ≤ r) :
    z < 2-a ∧ z < 17/10 ∧ z-6/5 < a ∧
    2*H+max (2*z-2-a) (z-r) < 1-s+u+a ∧
    2*H+max 0 (2/5-a) < 1-s+u ∧ 2*H+z-6/5 < 1-s+u := by
  obtain ⟨_,hi,hg,_,hu,hc,_,hs,_,hl,ha⟩ := h
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, by linarith⟩
  · rcases le_max_iff.mp (le_refl (max (2*z-2-a) (z-r))) with h|h <;> linarith
  · rcases le_max_iff.mp (le_refl (max 0 (2/5-a))) with h|h <;> linarith

theorem diagonal_gap {η δ u s e a v t π ξ l H c G V d z w : ℝ}
    (h : Strip η δ u s e a) (p : Rectangle u s a v t π ξ l H c G V d z)
    (hw : 6/5 ≤ w) (hw' : w ≤ z) :
    2*H+4*e-(23/20+2*η-δ)+z-w+2*max 0 (2*w-2-2*a) < 0 := by
  obtain ⟨_,_,_,hh,hz,hb⟩ := uniform_bounds h p
  obtain ⟨_,hi,hg,_,hu,hc,_,hs,he,hl,hupp⟩ := h
  have hp := p.primes
  have hx := p.relation
  have hr := (basic_degree p).2
  have ha := p.total
  have ht := p.loss
  rcases le_max_iff.mp (le_refl (max 0 (2*w-2-2*a))) with h'|h'
  · linarith
  · rcases le_max_iff.mp p.zero with hlam|hlam
    · linarith [p.degree, p.thin]
    · linarith [p.degree]

theorem projected_gap {η δ u s e a v t π ξ l H c G V d z : ℝ}
    (h : Strip η δ u s e a) (p : Rectangle u s a v t π ξ l H c G V d z) :
    4*e-(1-s+u)+max a (2*a-(1-s+u)/2)+4*a+z < G+V+2*d := by
  have low := (basic_degree p).1
  obtain ⟨_,_,_,_,_,env⟩ := uniform_bounds h p
  obtain ⟨_,hi,hg,_,hu,hc,_,hs,he,hl,_⟩ := h
  have hp := p.primes
  have hx := p.relation
  have hn := p.edges
  have hz := p.paths
  have hv := p.bound
  rcases le_max_iff.mp env with h|h <;>
    rcases le_max_iff.mp (le_refl (max a (2*a-(1-s+u)/2))) with hm|hm <;> linarith

/-- n counts vertices of a graph at a fixed denominator.
C counts distinct denominators. -/
theorem joint_exclusion {η δ u s e a v t π ξ l H c G V d z w n C : ℝ}
    (h : Strip η δ u s e a) (p : Rectangle u s a v t π ξ l H c G V d z)
    (hw : 6/5 ≤ w) (hw' : w ≤ z)
    (rotation : 2*d ≤ 2*max 0 (2*w-2-2*a)+n+2*(4*a-w)-(4*a-z))
    (projection : G+V+2*d ≤ C+(w-(1-s+u)+max a (2*a-(1-s+u)/2))+
      n+2*(4*a-w)-(4*a-z))
    (residues : C+n+2*(23/20+2*η-δ)-4*e ≤ w+max (C+(23/20+2*η-δ)) (2*(23/20+2*η-δ))) :
    False := by
  rcases spectral_rows residues with h'|h'
  · linarith [diagonal_gap h p hw hw', (basic_degree p).1]
  · linarith [projected_gap h p]

theorem strip_exponent {η δ : ℝ} (h : 31*δ+2*η = 1/20) :
    (23/20+2*η-δ)/2 = 89/155 + 32*η/31 ∧
    3/8+(1/5+η) - (89/155 + 32*η/31) = 1/1240 - η/31 := by
  constructor <;> linarith

theorem strip_sum {η d m : ℝ} (hd : 0 ≤ d)
    (cap : m ≤ 89/155 + 32*(η-3*d)/31) :
    m+d ≤ 89/155+32*η/31 := by linarith

#print axioms initial_layer
#print axioms delete_row
#print axioms five_slots
#print axioms analytic_margins
#print axioms basic_degree
#print axioms uniform_bounds
#print axioms remove_rows
#print axioms diagonal_gap
#print axioms projected_gap
#print axioms joint_exclusion
#print axioms strip_exponent
#print axioms strip_sum
end PrimeArcBounds
