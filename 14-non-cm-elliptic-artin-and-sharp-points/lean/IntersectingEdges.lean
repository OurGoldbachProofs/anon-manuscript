import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace IntersectingEdges
open Finset
abbrev Edge := Fin 6 × Fin 6
def meet (e f : Edge) : Prop := e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2

def color (e : Edge) : ℕ :=
  if e.2.val = 5 then (2*e.1.val)%5 else (e.1.val+e.2.val)%5

theorem proper (e f : Edge) (he : e.1 < e.2) (hf : f.1 < f.2)
    (hm : meet e f) (hc : color e = color f) : e = f := by
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := f
  simp only [meet,color] at hm hc
  simp only at he hf
  apply Prod.ext <;> simp only <;> split_ifs at hc <;> omega

theorem bound (F : Finset Edge) (h : ∀ e ∈ F, e.1 < e.2)
    (hF : ∀ e ∈ F, ∀ f ∈ F, meet e f) : F.card ≤ 5 := by
  have hi : Set.InjOn color (F : Set Edge) :=
    fun e he f hf => proper e f (h e he) (h f hf) (hF e he f hf)
  have sub : F.image color ⊆ range 5 := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    unfold color
    split <;> omega
  simpa [card_image_of_injOn hi] using card_le_card sub

def edges := (univ : Finset Edge).filter fun e => e.1 < e.2

theorem fifteen : edges.card = 15 := by decide +kernel

theorem generate (F : Finset Edge) (h : F ⊆ edges)
    (hF : ∀ e ∈ F, ∀ f ∈ F, meet e f) : 10 ≤ (edges \ F).card := by
  rw [card_sdiff_of_subset h, fifteen]
  have b := bound F (fun e he => (mem_filter.mp (h he)).2) hF
  omega

theorem sharp : ∃ F : Finset Edge, F ⊆ edges ∧ F.card = 5 ∧
    ∀ e ∈ F, ∀ f ∈ F, meet e f := by
  refine ⟨edges.filter (fun e => e.1 = 0), filter_subset _ _, by decide +kernel, ?_⟩
  intro e he f hf
  exact Or.inl ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

theorem crossing (a b c : ℕ) (ha : a+b ≤ 8) (hb : b+c ≤ 8)
    (hc : c+a ≤ 8) (ht : 11 ≤ a+b+c) :
    (a+b = 8 ∨ b+c = 8 ∨ c+a = 8) ∧
    (12 ≤ a+b+c → a = 4 ∧ b = 4 ∧ c = 4) := by omega

theorem pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    3 ≤ a+b+1/(a*b) := by
  have x := Real.sqrt_pos.mpr ha
  have y := Real.sqrt_pos.mpr hb
  have hh : 3 ≤ (Real.sqrt a)^2+(Real.sqrt b)^2+1/(Real.sqrt a*Real.sqrt b)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (Real.sqrt a*Real.sqrt b)^2 by positivity)
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    let u := Real.sqrt a
    let v := Real.sqrt b
    have h : 0 ≤ (u-v)^2*(u*v)^2 + (2*u*v+1)*(u*v-1)^2 := by
      unfold u v
      positivity
    unfold u v at h
    linarith only [h]
  rwa [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at hh

theorem triple (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9 ≤ 2*(a+b+c)+(1/(a*b)+1/(b*c)+1/(c*a)) := by
  linarith only [pair a b ha hb,pair b c hb hc,pair c a hc ha]

theorem cost (A B r D : ℝ) (hr : 0 < r)
    (h : 9*D ≤ 2*r*A+B/r^2) : D ≤ (2*r^3*A+B)/(9*r^2) := by
  rw [le_div_iff₀ (by positivity)]
  field_simp at h
  linarith only [h]

theorem pencil :
    (194/1000:ℚ)+(2*(1/4)+2/9)/3 < 1-1/16-4/81-1/625-1/625 ∧
    (2*(1/4)*(3/2)^3+3/4)/(9*(3/2)^2) < (1:ℚ)/8 := by norm_num

-- Count valid partitions using the fixed-pair determinant sum.
theorem cauchyBinet (u v w z : ℝ) :
    (1-u)*(1-z)-v*w = 1-(u+z)+(u*z-v*w) := by ring

theorem manyPartitions (d : ℕ) (h : 462*15 ≤ d*(3*6)) : 385 ≤ d := by omega

theorem multiplicity (m z : ℕ) (hm : m ≤ 9)
    (h : 2*z + (12-4*m%12)*(4*m/12)*(4*m/12-1) +
        (4*m%12)*(4*m/12+1)*(4*m/12) ≤ m*(m-1)) : z ≤ 3 := by
  interval_cases m <;> norm_num at h <;> omega

theorem atom :
    (35/108:ℚ)<13/40 ∧ 3*(13/40:ℚ)/2^2<1/4 ∧
    3*(13/40:ℚ)*2^4/385 < (73/100)/(3*(22/7)) ∧
    (73/100:ℚ)^2 < 3/4*(855/1000)^2 := by norm_num


theorem dependentBudget :
    let a : ℚ := 16/100
    let b : ℚ := 165/1000
    let s : ℚ := 1305/1000
    let x : ℚ := 212/100
    let y : ℚ := 424/100
    let z : ℚ := 32/10
    a+b>35/108 ∧ 48*a^2 < s^4 ∧
    (a^3*s^4)^2*9 < 4961/1000*((314159/100000)^3/(8*(15294/1000)))^6 ∧
    a/s^2 + b*(2/x) < 1/4 ∧ a/s^2 + b*(1/x+2/y) < 1/4 ∧
    a/s^2 + b*(3/z) < 1/4 ∧
    b*x*y/10 < (147/100)/(3*(22/7)) ∧
    b*x^2/6 < (147/100)/(3*(22/7)) ∧
    b*20*z^2/275 < (147/100)/(3*(22/7)) := by norm_num

end IntersectingEdges

#print axioms IntersectingEdges.proper
#print axioms IntersectingEdges.bound
#print axioms IntersectingEdges.fifteen
#print axioms IntersectingEdges.generate
#print axioms IntersectingEdges.sharp
#print axioms IntersectingEdges.crossing
#print axioms IntersectingEdges.pair
#print axioms IntersectingEdges.triple
#print axioms IntersectingEdges.cost
#print axioms IntersectingEdges.pencil
#print axioms IntersectingEdges.cauchyBinet
#print axioms IntersectingEdges.manyPartitions
#print axioms IntersectingEdges.multiplicity
#print axioms IntersectingEdges.atom
#print axioms IntersectingEdges.dependentBudget
