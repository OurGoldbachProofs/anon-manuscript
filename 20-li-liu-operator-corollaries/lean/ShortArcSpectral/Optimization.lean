module
public import Arcs
public import Twists

@[expose] public section
namespace ShortArcSpectral

/-- Baseline and the new Schur tail together. The zero exponent endpoint
describes this relaxation even when the actual arithmetic count vanishes. -/
noncomputable def envelope (β : ℝ) : ℝ :=
  if β < 1/5 then 1/3+β
  else if β ≤ 5/8 then 3/8+β
  else 1+min ((β-5/8)/3) (2*(β-3/5)/7)

theorem envelope_bound {β m d : ℝ} (hb : β ≤ 1) (h : Layer β m d) :
    m+d ≤ envelope β := by
  unfold envelope
  obtain ⟨h₁,h₂,h₃⟩ := general_bound h hb
  split
  · rename_i ha
    linarith [thin h (by linarith [h.2.2.1])]
  split
  · linarith
  · rw [max_eq_right (by linarith : β ≤ 1+(β-5/8)/3)] at h₂
    rw [max_eq_right (by linarith : β ≤ 1+2*(β-3/5)/7)] at h₃
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith)

theorem upper_layer {β : ℝ} (lo : 5/8 ≤ β) :
    let d := min ((β-5/8)/3) (2*(β-3/5)/7)
    Layer β 1 d := by
  intro d
  have h₀ : 0 ≤ d := le_min (by linarith) (by linarith)
  have h₁ : d ≤ (β-5/8)/3 := min_le_left _ _
  have h₂ : d ≤ 2*(β-3/5)/7 := min_le_right _ _
  refine ⟨by norm_num,le_rfl,h₀,?_,?_⟩
  · refine le_trans ?_ (add_le_add_right (le_max_left _ _) β)
    suffices band d ≤ β-3*d by linarith
    unfold band
    exact max_le (by linarith) (min_le_of_right_le (by linarith))
  · refine le_trans ?_ (add_le_add_right (le_max_left _ _) β)
    norm_num [rowCost]
    linarith

theorem envelope_exact {β : ℝ} (lo : 0 ≤ β) :
    ∃ m d : ℝ, Layer β m d ∧ m+d = envelope β := by
  unfold envelope
  split
  · refine ⟨1/3+β,0,⟨by linarith,by linarith,le_rfl,?_,?_⟩,by ring⟩
    · norm_num [band]
      linarith
    refine le_trans ?_ (add_le_add_right (le_max_left _ _) β)
    unfold rowCost
    rw [← sub_le_iff_le_add']
    refine le_min (le_max_of_le_left ?_) (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith
  split
  · exact ⟨_,_,middle_saturation (by linarith) (by assumption), by ring⟩
  · exact ⟨_,_,upper_layer (by linarith),rfl⟩

theorem crossing (β : ℝ) :
    2*(β-3/5)/7 < (β-5/8)/3 ↔ 31/40 < β := by
  constructor <;> intro h <;> linarith

/-- A large-value slice may have only a fraction of the original set.
The term r is the logarithmic cost of passing to that fraction. -/
theorem arbitrary_energy {k β d a b l r : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r)
    (size : 3*d+r ≤ β) (gap : k*(β-3*d) < l)
    (row : k*(3*d+r-β) ≤ max (-l) (b-a+2*k*r)) :
    a ≤ b+2*k*(β-3*d) := by
  have kn : 0 ≤ k := by linarith
  have h₁ := mul_nonneg kn hr
  have h₂ := mul_le_mul_of_nonneg_left size kn
  rcases le_total (-l) (b-a+2*k*r) with h|h
  · rw [max_eq_right h] at row; linarith
  · rw [max_eq_left h] at row; linarith

/-- For two distinct parities a shared nonresidue of two creates exactly
one conflict. A residue of two allows both pivots. -/
theorem opposite_pivots : ∀ e z : Bool,
    (e ^^ z) ≠ (e ^^ z ^^ true) ∧ (e ^^ (!e)) = true := by decide +kernel

theorem fixed_seventy : ∀ i : Fin 4,
    (((if i.val % 2 = 0 then 255 else 153 : Nat) &&&
      (if i.val % 2 = 0 then 0 else 255)) &&& 102) = 0 := by decide +kernel

/-- Negative signs have indices 4 through 7. The two low bits in the
table are the number of nonresidues among the three common right primes
and the high bit is the crossed left prime. -/
def maskE (i : Nat) : Nat :=
  match i with
  | 0 => 254 | 1 => 79 | 2 => 4 | 3 => 0
  | 4 => 223 | 5 => 247 | 6 => 67 | _ => 0
def maskO (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 187 | 2 => 187 | 3 => 255
  | 4 => 0 | 5 => 11 | 6 => 191 | _ => 255

theorem negative_three :
    (∀ i : Fin 8, (maskE i.val &&& maskO i.val &&& 240) = 0) ∧
    maskE 1 &&& maskO 1 = 11 := by decide +kernel

#print axioms envelope_bound
#print axioms upper_layer
#print axioms envelope_exact
#print axioms crossing
#print axioms arbitrary_energy
#print axioms opposite_pivots
#print axioms fixed_seventy
#print axioms negative_three
end ShortArcSpectral
