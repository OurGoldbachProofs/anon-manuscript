import Mathlib
import UniformLangHeight.ArithmeticInputs
import UniformLangHeight.EquationSpace
import UniformLangHeight.TwistCoordinates
import UniformLangHeight.EllipticOrbit
import UniformLangHeight.ChartDichotomy
import UniformLangHeight.FieldAndCurve
import UniformLangHeight.GramBounds
import UniformLangHeight.TorsionCounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight

/-- Cost of transferring a bound on the auxiliary product to its first
factor. The stable lower bound is uniform in the other factors. -/
def ProductHeight (f total offset : ℝ) : Prop := f ≤ total + offset

theorem fieldUniform {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    {alg : AddSubgroup A → Prop} {geo : AddSubgroup G → Prop}
    {R : AddSubgroup A} {T : AddSubgroup G} {S : Set A}
    {q : A → ℝ} {p : G → ℝ} {ι : Fin 8 → A →+ G}
    {H H₀ η t e C s u f δ a d z : ℝ} {b g : ℕ}
    (maps : PolarizedDescent.ZarhinMaps alg geo ι)
    (pull : PolarizedDescent.Pullback ι q p R T e)
    (dense : PolarizedDescent.Generates alg S)
    (small : ∀ x ∈ S, x ∈ R ∧ q x ≤ t)
    (alt : ChartDichotomy.Small T p geo H H₀ η ∨
      ∃ v, ChartDichotomy.Large v T p geo H b)
    (quad : TranslateIntersection.QuadraticBound p)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hb : 4^b ≤ C) (hc : H₀ ≤ C*η) (hh : 1 ≤ H)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (stable : PolarizedDescent.StableComparison s H a)
    (base : PolarizedDescent.BaseChange g s u δ)
    (mark : PolarizedDescent.MarkedExtension H (e*t) d δ)
    (prod : ProductHeight f u z) :
    max 1 f ≤ (1+a+g*d+z)*C*e*t := by
  have hpos : 1 ≤ C := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)).trans hb
  have et := mul_nonneg he ht
  have hH := ChartDichotomy.control alt quad
    (PolarizedDescent.jointGeneration maps dense)
    (PolarizedDescent.jointBound pull he small) et hb hc
  have h1 := hh.trans hH
  have h2 := PolarizedDescent.traceBudget ha hd hpos et stable base mark hH
  have ha' := mul_nonneg (add_nonneg ha (mul_nonneg (Nat.cast_nonneg g) hd))
    (show 0 ≤ C*(e*t) by linarith only [h1])
  have hz' := mul_le_mul_of_nonneg_left h1 hz
  unfold ProductHeight at prod
  apply max_le <;> linarith only [h1,h2,ha',hz',prod,hz]

theorem commonSubgroup {G : Type*} [AddCommGroup G] {geo : AddSubgroup G → Prop}
    {R : AddSubgroup G} {q : G → ℝ} {k H : ℝ}
    (hp : 0 < H) (hk : 0 < k)
    (h : ∀ S : Set G, PolarizedDescent.Generates geo S →
      (∀ x ∈ S, x ∈ R ∧ q x ≤ H/(2*k)) → H ≤ k*(H/(2*k))) :
    ∃ J, geo J ∧ J ≠ ⊤ ∧ ∀ x ∈ R, q x ≤ H/(2*k) → x ∈ J := by
  by_contra! hn
  let S := {x | x ∈ R ∧ q x ≤ H/(2*k)}
  have hs : PolarizedDescent.Generates geo S := by
    intro J hj hS
    by_contra hne
    obtain ⟨x,hx,hq,hj'⟩ := hn J hj hne
    exact hj' (hS ⟨hx,hq⟩)
  have t := h S hs (fun _ hx => hx)
  rw [show k*(H/(2*k)) = H/2 by field_simp] at t
  linarith

theorem densePoint {G : Type*} [AddCommGroup G] {alg : AddSubgroup G → Prop}
    {q : G → ℝ} {x : G} {h : ℝ} {J : AddSubgroup G}
    (hd : PolarizedDescent.Generates alg {x}) (hj : alg J) (hp : J ≠ ⊤)
    (hs : q x ≤ h → x ∈ J) : h < q x := by
  by_contra! hx
  exact hp (hd J hj (Set.singleton_subset_iff.mpr (hs hx)))

end UniformLangHeight

#print axioms UniformLangHeight.fieldUniform
#print axioms UniformLangHeight.commonSubgroup
#print axioms UniformLangHeight.densePoint
