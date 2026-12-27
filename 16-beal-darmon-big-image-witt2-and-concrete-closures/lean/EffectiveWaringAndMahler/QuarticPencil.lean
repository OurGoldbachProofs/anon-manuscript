import Mathlib
import EffectiveWaringAndMahler.RationalDoubling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.QuarticPencil

theorem finiteQuadratic (a b c : ℚ) (h : a ≠ 0 ∨ b ≠ 0) :
    {x : ℚ | a*x^2+b*x+c = 0}.Finite := by
  by_cases ht : ∃ x : ℚ, a*x^2+b*x+c = 0
  · obtain ⟨x,hx⟩ := ht
    refine ((Set.finite_singleton x).union (Set.finite_singleton (-b/a-x))).subset ?_
    intro y hy
    change a*y^2+b*y+c = 0 at hy
    have he : (y-x)*(a*(y+x)+b) = 0 := by linear_combination hy - hx
    rcases mul_eq_zero.mp he with h0 | h1
    · exact Or.inl (sub_eq_zero.mp h0)
    have ha : a ≠ 0 := by intro hz; rw [hz] at h1; simp at h1; tauto
    right
    change y = -b/a-x
    field_simp
    linarith
  · exact Set.finite_empty.subset fun x hx => (ht ⟨x,hx⟩).elim

theorem throughFiniteFibres {S T : Set ℚ} (h : S.Infinite) (F : ℚ → Set ℚ)
    (hf : ∀ z, (F z).Finite) (hc : ∀ x ∈ S, ∃ z ∈ T, x ∈ F z) : T.Infinite := by
  intro ht
  exact h ((ht.biUnion (t := F) (fun z _ => hf z)).subset
    fun x hx => by
      obtain ⟨z,hz,hx'⟩ := hc x hx
      exact Set.mem_iUnion₂.mpr ⟨z,hz,hx'⟩)

def transition (a b c d e z U : ℚ) :=
  z^2*U^2+(-2*d*z-4*e^2)*U+(d^2-4*e^2*(a*z^2+b*z+c))

theorem invertPoint {a b c d e U V : ℚ} (ha : a < 0) (he : e ≠ 0)
    (h : RationalDoubling.onCubic c (b*d-4*a*e^2) (a*d^2+b^2*e^2-4*a*c*e^2) U V) :
    ∃ z Y : ℚ, Y^2 = a*z^4+b*z^3+c*z^2+d*z+e^2 ∧ transition a b c d e z U = 0 := by
  let K := U^2-4*a*e^2
  have hk : K ≠ 0 := by
    have : 4*a*e^2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero he)
    unfold K
    nlinarith
  let z := (2*e*V+d*U+2*b*e^2)/K
  let Y := (U*z^2-d*z-2*e^2)/(2*e)
  have hz : z*K = 2*e*V+d*U+2*b*e^2 := div_mul_cancel₀ _ hk
  have hY : Y*(2*e) = U*z^2-d*z-2*e^2 := div_mul_cancel₀ _ (by positivity)
  have ht : transition a b c d e z U = 0 := by
    apply mul_left_cancel₀ hk
    unfold K at hz ⊢
    unfold transition
    unfold RationalDoubling.onCubic at h
    linear_combination (z*(U^2-4*a*e^2)-d*U-2*b*e^2+2*e*V)*hz + 4*e^2*h
  refine ⟨z,Y,?_,ht⟩
  apply mul_left_cancel₀ (show (2*e)^2 ≠ 0 by positivity)
  unfold transition at ht
  linear_combination (Y*(2*e)+U*z^2-d*z-2*e^2)*hY + z^2*ht

theorem infinitePencil {a b c d e : ℚ} (ha : a < 0) (he : e ≠ 0)
    (h : {U : ℚ | ∃ V, RationalDoubling.onCubic c (b*d-4*a*e^2)
      (a*d^2+b^2*e^2-4*a*c*e^2) U V}.Infinite) :
    {z : ℚ | ∃ Y : ℚ, Y^2 = a*z^4+b*z^3+c*z^2+d*z+e^2}.Infinite := by
  apply throughFiniteFibres h (fun z => {U | transition a b c d e z U = 0})
  · intro z
    apply finiteQuadratic
    by_cases hz : z = 0
    · right;rw [hz];simp [he]
    · exact Or.inl (by positivity)
  · rintro U ⟨V,hV⟩
    obtain ⟨z,Y,hY,ht⟩ := invertPoint ha he hV
    exact ⟨z,⟨Y,hY⟩,ht⟩

set_option maxRecDepth 4096 in
theorem integralSeed : RationalDoubling.available (-14035127773)
    199589225927873472884 (-1708606306989524454220084810364) 0 := by
  let u : ℤ := 14226330736432289613850906889959708511230203205097057200562772140524561
  let d : ℤ := 1069175880085749242463452240073756555562213211035517927040000
  let y : ℚ :=
    999882609889144498991602575594477684729422687124371777446066674396003310499129349242058039500153602322809 /
    1105538138156329975670165255052104251783797948778622730010439196741328412864847739392000000
  refine ⟨(u:ℚ)/d,y,u,d,?_,?_,?_,?_,?_,?_⟩
  · norm_num [RationalDoubling.onCubic,u,d,y]
  · rw [div_mul_cancel₀ _ (by norm_num [d])]
  · rw [Int.odd_iff];norm_num [u]
  · rw [Int.even_iff];norm_num [d]
  · norm_num [d]
  · simp

def elkiesPolynomial (x : ℚ) :=
  -31790*x^4+36941*x^3-56158*x^2+28849*x+22030

theorem infiniteQuartic : {x : ℚ | ∃ y : ℚ, y^2 = elkiesPolynomial x}.Infinite := by
  have hg := RationalDoubling.infiniteAbscissae integralSeed
  have hi := infinitePencil (b := 21193407) (c := -14035127773)
    (d := 3751065898092) (by norm_num : (-31790:ℚ) < 0) (by norm_num : (30731278:ℚ) ≠ 0)
    (by norm_num at hg ⊢;exact hg)
  have hj : Set.InjOn (fun z : ℚ => (z-31)/467) {z : ℚ | ∃ Y : ℚ,
      Y^2 = -31790*z^4+21193407*z^3+ -14035127773*z^2+3751065898092*z+30731278^2} := by
    intro x _ y _ h
    dsimp at h
    linarith
  apply (hi.image hj).mono
  rintro _ ⟨z,⟨Y,hY⟩,rfl⟩
  refine ⟨Y/467^2,?_⟩
  unfold elkiesPolynomial
  linear_combination hY / 467^4

end EffectiveWaringAndMahler.QuarticPencil

#print axioms EffectiveWaringAndMahler.QuarticPencil.finiteQuadratic
#print axioms EffectiveWaringAndMahler.QuarticPencil.throughFiniteFibres
#print axioms EffectiveWaringAndMahler.QuarticPencil.invertPoint
#print axioms EffectiveWaringAndMahler.QuarticPencil.infinitePencil
#print axioms EffectiveWaringAndMahler.QuarticPencil.integralSeed
#print axioms EffectiveWaringAndMahler.QuarticPencil.infiniteQuartic
