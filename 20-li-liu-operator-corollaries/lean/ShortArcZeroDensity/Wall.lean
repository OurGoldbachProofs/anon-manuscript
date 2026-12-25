module

public import ShortArcZeroDensity.Band

@[expose] public section

namespace ShortArcZeroDensity

/-- Area and line losses for the *pairs actually used*, with k = log_Q K. -/
def Line (u x α β : ℝ) : Prop :=
  ∃ p k : ℝ, 1/2 ≤ p ∧ 0 ≤ k ∧
    4-u ≤ 2*(2-p)+k + max (p-k-α) (x+(p-k)/2-β) + (x+(p-k)/2)

theorem line_bound {u x α β : ℝ} (hu : 0 ≤ u) (h : Line u x α β) :
    1/4 + min α (β/2) ≤ u+x := by
  obtain ⟨p,k,hp,hk,hm⟩ := h
  rcases le_total (p-k-α) (x+(p-k)/2-β) with h|h
  · rw [max_eq_right h] at hm
    linarith [min_le_right α (β/2)]
  · rw [max_eq_left h] at hm
    linarith [min_le_left α (β/2)]

theorem line_witness (α β : ℝ) :
    Line 0 (1/4 + min α (β/2)) α β := by
  refine ⟨1/2,0,le_rfl,le_rfl,?_⟩
  rcases le_total α (β/2) with h|h
  · rw [min_eq_left h]
    linarith [le_max_left (1/2-0-α) (1/4+α+(1/2-0)/2-β)]
  · rw [min_eq_right h]
    linarith [le_max_right (1/2-0-α) (1/4+β/2+(1/2-0)/2-β)]

/-- w = 2v - 1/5, d = a - 2/5, R = log_Q of the row width.
The bounds retain both costs, including the primitive one-line cost. -/
def Graph (u w ρ : ℝ) : Prop :=
  ∃ d σ e π₀ ξ R D h z : ℝ,
    0 ≤ w ∧ -4*w/3 ≤ d ∧ σ ≤ u ∧ 0 ≤ σ ∧
    0 ≤ e ∧ 0 ≤ π₀ ∧ 0 ≤ ξ ∧
    h = 2*(u-e)+2*σ-3*π₀-ξ+min w (max 0 (2*d+w-2*σ)) ∧
    z = 6/5+w-2*u+e+2*π₀+ξ+2*h ∧
    6/5 ≤ R ∧ R ≤ 4*(2/5+d)-D ∧ 4*(2/5+d)-D ≤ z ∧
    2*(2/5+d)-h ≤ (R-(4/5-w))/2 + (4*(2/5+d)-R) - D/2 +
      max 0 (2*R-2-2*(2/5+d)-ρ)

theorem graph_bound {u w ρ : ℝ} (b : u+w ≤ 51/1000) (g : Graph u w ρ) :
    ρ + 35*w/6 ≤ 16*(u+w-1/20) := by
  obtain ⟨d,σ,e,π₀,ξ,R,D,h,z,hw,hd,hs,_,he,hp,hx,hh,hz,lo,hi,top,rot⟩ := g
  have hl := min_le_left w (max 0 (2*d+w-2*σ))
  rcases le_total (2*R-2-2*(2/5+d)-ρ) 0 with h'|h'
  · rw [max_eq_left h'] at rot; linarith
  · rw [max_eq_right h'] at rot; linarith

theorem graph_witness (δ : ℝ) (hδ : 0 ≤ δ) :
    Graph (1/20+δ) 0 (16*δ) := by
  refine ⟨0,1/20+δ,0,0,0,3/2+6*δ,1/10-6*δ,1/5+4*δ,3/2+6*δ,?_⟩
  rw [max_eq_left (show 2*0+0-2*(1/20+δ) ≤ 0 by linarith), min_self]
  refine ⟨by norm_num,by norm_num,le_rfl,by linarith,le_rfl,le_rfl,le_rfl,
    by ring,by ring,by linarith,by linarith,by linarith,?_⟩
  linarith [le_max_right (0 : ℝ) (2*(3/2+6*δ)-2-2*(2/5+0)-16*δ)]

def Table (s α β ρ : ℝ) : Prop :=
  (∃ u x, 0 ≤ u ∧ s = u+x ∧ Line u x α β) ∨
  (∃ u w, s = u+w+1/5 ∧ Graph u w ρ)

theorem sharp {α β ρ δ : ℝ} (hr : 0 ≤ ρ)
    (hd : δ ≤ 1/1000) :
    (∀ s, Table s α β ρ → 1/4+δ ≤ s) ↔ δ ≤ α ∧ 2*δ ≤ β ∧ 16*δ ≤ ρ := by
  constructor
  · intro all
    have h := all _ (Or.inl ⟨0,_,le_rfl,(zero_add _).symm,line_witness α β⟩)
    have t : Table (1/20+ρ/16+0+1/5) α β ρ := by
      right
      refine ⟨1/20+ρ/16,0,rfl,?_⟩
      have e := graph_witness (ρ/16) (by linarith)
      rwa [show 16*(ρ/16) = ρ by ring] at e
    have g := all _ t
    refine ⟨?_,?_,?_⟩ <;> linarith [min_le_left α (β/2),min_le_right α (β/2)]
  · rintro ⟨h₁,h₂,h₃⟩ s (⟨u,x,hu,h,hL⟩|⟨u,w,h,hG⟩)
    · linarith [line_bound hu hL, le_min h₁ (show δ ≤ β/2 by linarith)]
    · by_contra! bad
      have g := graph_bound (by linarith : u+w ≤ 51/1000) hG
      obtain ⟨_,_,_,_,_,_,_,_,_,hw,_⟩ := hG
      linarith

/-- Exploit the original denominator restriction in the one-dimensional
part of the *second* lattice. Only the area loss remains relevant. -/
def RefinedLine (u x α : ℝ) : Prop :=
  ∃ p k : ℝ, 1/2 ≤ p ∧ 0 ≤ k ∧
    4-u ≤ 2*(2-p)+k + max (p-k-α) (min u x+(p-k)/2) + (x+(p-k)/2)

theorem refined_line_bound {u x α : ℝ} (h : RefinedLine u x α) :
    min (1/4+α) (1/3) ≤ u+x := by
  obtain ⟨p,k,hp,hk,hm⟩ := h
  rcases le_total (p-k-α) (min u x+(p-k)/2) with h|h
  · rw [max_eq_right h] at hm
    exact min_le_of_right_le (by linarith [min_le_left u x,min_le_right u x])
  · rw [max_eq_left h] at hm
    exact min_le_of_left_le (by linarith)

theorem refined_witness (α : ℝ) : RefinedLine 0 (1/4 + α) α := by
  refine ⟨1/2,0,le_rfl,le_rfl,?_⟩
  linarith [le_max_left (1/2-0-α) (min 0 (1/4+α)+(1/2-0)/2)]

def Improved (s α ρ : ℝ) : Prop :=
  (∃ u x, s = u+x ∧ RefinedLine u x α) ∨
  (∃ u w, s = u+w+1/5 ∧ Graph u w ρ)

theorem improved_sharp {α ρ δ : ℝ} (hr : 0 ≤ ρ) (hd : δ ≤ 1/1000) :
    (∀ s, Improved s α ρ → 1/4+δ ≤ s) ↔ δ ≤ α ∧ 16*δ ≤ ρ := by
  constructor
  · intro all
    have h := all _ (Or.inl ⟨0,_,(zero_add _).symm,refined_witness α⟩)
    have t : Improved (1/20+ρ/16+0+1/5) α ρ := by
      right
      refine ⟨1/20+ρ/16,0,rfl,?_⟩
      have e := graph_witness (ρ/16) (by linarith)
      rwa [show 16*(ρ/16) = ρ by ring] at e
    exact ⟨by linarith,by linarith [all _ t]⟩
  · rintro ⟨h₁,h₂⟩ s (⟨u,x,h,hL⟩|⟨u,w,h,hG⟩)
    · exact le_trans (le_min (by linarith) (by linarith)) (h.symm ▸ refined_line_bound hL :
        min (1/4+α) (1/3) ≤ s)
    · by_contra! bad
      have g := graph_bound (by linarith : u+w ≤ 51/1000) hG
      obtain ⟨_,_,_,_,_,_,_,_,_,hw,_⟩ := hG
      linarith

#print axioms refined_line_bound
#print axioms refined_witness
#print axioms improved_sharp

#print axioms line_bound
#print axioms line_witness
#print axioms graph_bound
#print axioms graph_witness
#print axioms sharp

end ShortArcZeroDensity
