import TwistCompatibility.Elliptic.Padic.Masks

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

open Restoration
variable {h k x : ℚ_[p]} {a b c f g j : Class}

/-- Exponent in the odd Hilbert symbol. -/
def symbol (e : 𝔽) (a b : Class) : 𝔽 := a.1*b.2 + a.2*b.1 + e*a.1*b.1

theorem diagonal (e : 𝔽) (a b : Class) : symbol e (a+b) (a+((0,e)+b)) = 0 := by
  revert e a b
  decide +kernel

theorem shifted_zero (hp : p ≠ 2) (s : Distinct h k) (m : Hit h k a b c) :
    symbol (bit (-1 : ZMod p)) (a+cl h) (b+cl (-h)) = 0 := by
  by_cases hn : a = b
  · rw [cl_neg s.left,mn,← hn,diagonal]
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,m⟩
  · contradiction
  rcases pair_depth hp s.left m.2.1 m.2.2.1 hn with ha|hb|he
  · rw [ha,twice]
    simp [symbol]
  · rw [hb,twice]
    simp [symbol]
  simp [symbol,he.1,he.2,parity_same (norm_neg h),CharTwo.add_self_eq_zero]

theorem polarization (e : 𝔽) (a b f g u v : Class) :
    hilbert e (columns a b) (columns f g) =
      symbol e (a+f+u) (b+g+v) + symbol e (a+u) (b+v) + symbol e (f+u) (g+v) + symbol e u v := by
  simp [symbol,hilbert,columns,Upstream.Graph.pair]
  grind

theorem orthogonal (hp : p ≠ 2) (s : Distinct h k) (m : Hit h k a b c) (n : Hit h k f g j) :
    hilbert (bit (-1 : ZMod p)) (columns a b) (columns f g) = 0 := by
  have hz := shifted_zero hp s (zero_hit h k)
  rw [zero_add,zero_add] at hz
  rw [polarization _ _ _ _ _ (cl h) (cl (-h)),shifted_zero hp s (add_hit hp s m n),
    shifted_zero hp s m,shifted_zero hp s n,hz,zero_add,zero_add,zero_add]

theorem kummer_pair (hp : p ≠ 2) (s : Distinct h k) (P Q : Point h k) :
    hilbert (bit (-1 : ZMod p))
      (columns (kummerMap h k P).1 (kummerMap h k P).2.1)
      (columns (kummerMap h k Q).1 (kummerMap h k Q).2.1) = 0 :=
  orthogonal hp s (c := (kummerMap h k P).2.2) (j := (kummerMap h k Q).2.2)
    ((range_iff hp s).mp ⟨P,rfl⟩) ((range_iff hp s).mp ⟨Q,rfl⟩)

theorem same_class (hp : p ≠ 2) {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    cl x = cl y ↔ ∃ u : ℚ_[p], u ≠ 0 ∧ x = y*u^2 := by
  constructor
  · intro he
    have hs := (square_iff hp (mul_ne_zero hx hy)).mpr (by rw [cl_mul hx hy,he,twice])
    obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp hs
    have hn : w ≠ 0 := fun h => mul_ne_zero hx hy (by rw [hw,h]; simp)
    refine ⟨w/y,div_ne_zero hn hy,?_⟩
    field_simp
    exact hw
  rintro ⟨u,hu,rfl⟩
  rw [cl_mul hy (pow_ne_zero 2 hu),cl_square (pow_ne_zero 2 hu) (IsSquare.sq _),add_zero]

theorem all_classes (hp : p ≠ 2) (a : Class) : ∃ x : ℚ_[p], x ≠ 0 ∧ cl x = a := by
  obtain ⟨u,hu,he⟩ := nonsquare_unit (p := p) hp
  have hn := nonzero_norm (unit_norm hu)
  have d : ∀ t : 𝔽, t = 0 ∨ t = 1 := by decide +kernel
  obtain ⟨i,j⟩ := a
  rcases d i with rfl|rfl <;> rcases d j with rfl|rfl
  · exact ⟨1,one_ne_zero,cl_square one_ne_zero IsSquare.one⟩
  · exact ⟨u,hn,he⟩
  · exact ⟨p,prime_ne,cl_prime⟩
  exact ⟨_,mul_ne_zero prime_ne hn,by rw [cl_mul prime_ne hn,cl_prime,he]; rfl⟩

end TwistCompatibility.Elliptic.Odd
