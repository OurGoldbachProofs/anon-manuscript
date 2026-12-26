import TwistCompatibility.Genus2.NonSplit.Kummer
import TwistCompatibility.Genus2.PadicGeneral.GraphTest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

open Polynomial
namespace Roots
variable {K E I : Type} [Field K] [Field E] [Algebra K E] [Fintype I]
  {f : I → K[X]} {q : Bool} (R : Roots f q E)

theorem orbit_iff [Normal K E] (hf : ∀ j, Irreducible (f j) ∧ (f j).Monic)
    (i j : Fin 6) : R.component i = R.component j ↔ ∃ g, R.action g i = j := by
  constructor
  · intro h
    have ha := (R.locate_iff i _).mp h
    have hb := (R.locate_iff j _).mp rfl
    cases hi : R.r i <;> rw [hi] at ha <;> cases hj : R.r j <;> rw [hj] at hb
    · exact ⟨1,R.inj (by rw [conjugate,hi,hj]; rfl)⟩
    · rw [show R.component j = none from ha] at hb
      exact False.elim hb
    · rw [show R.component j = none from hb] at ha
      exact False.elim ha
    rename_i x y
    cases he : R.component j <;> rw [he] at ha hb
    · exact False.elim ha
    rename_i a
    have hx := minpoly.eq_of_irreducible_of_monic (x := x) (hf a).1 ha (hf a).2
    have hy := minpoly.eq_of_irreducible_of_monic (x := y) (hf a).1 hb (hf a).2
    obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp (hy.symm.trans hx)
    exact ⟨g,R.inj (by rw [conjugate,hi,hj]; exact congrArg some hg)⟩
  rintro ⟨g,rfl⟩
  exact (R.constant_on_orbits g i).symm

/-- An exact description even with inertia. Each irreducible factor has
one bit, the six bits have even weight, and adding the constant word is free. -/
theorem fixed_iff [Normal K E] (hf : ∀ j, Irreducible (f j) ∧ (f j).Monic)
    (v : V) : v ∈ invariants R.action ↔
      ∃ w : Option I → F, ∀ i, binary v i = w (R.component i) := by
  rw [mem_invariants]
  constructor
  · intro h
    classical
    let w (a : Option I) := if ha : ∃ j, R.component j = a then binary v ha.choose else 0
    refine ⟨w,fun i => ?_⟩
    have he : ∃ j, R.component j = R.component i := ⟨i,rfl⟩
    rw [show w (R.component i) = binary v he.choose from dite_eq_left he]
    obtain ⟨g,hg⟩ := (R.orbit_iff hf _ _).mp he.choose_spec
    exact (congrArg (binary v) hg.symm).trans (h g he.choose)
  rintro ⟨w,hw⟩ g i
  rw [hw,hw,constant_on_orbits]

/-- Both rows use the six branch labels, with the first row recording valuations.
The second row may even be arbitrary. -/
def possible (s : Fiber 2) : Prop :=
  ∃ (u : AlgebraUnits f) (χ : (i : I) → squareClasses (AdjoinRoot (f i)) → F)
    (b : F) (h : R.readBits χ (classes f R.coprime u) b ∈ EvenWords),
    cut ⟨_,h⟩ = s 0

theorem projected {S : Set (Fiber 2)} (hs : S ⊆ {s | R.possible s}) :
    (Submodule.span F S).map (LinearMap.proj 0) ≤ invariants R.action := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  intro s h
  obtain ⟨u,χ,b,he,e⟩ := hs h
  change s 0 ∈ invariants R.action
  rw [← e]
  exact R.etale_invariant χ u b he

open Local.Orbit (Mat J Congruent form)
open Matrix hiding J

theorem graph_forces_split [FiniteDimensional K E] [IsGalois K E]
    {S : Set (Fiber 2)} (hs : S ⊆ {s | R.possible s})
    (A : Mat) (full : ∀ s : Fiber 2, s 1 = A *ᵥ s 0 → s ∈ Submodule.span F S) :
    R.Split := by
  rw [split_iff]
  refine top_unique fun v _ => R.projected hs ?_
  exact ⟨![v,A *ᵥ v],full _ rfl,rfl⟩

/-- A simultaneous difference in the sense of PadicGeneral.Endpoints.
This is a test on the entire four-dimensional branch space. -/
def HasLabel (S T : Set (Fiber 2)) (k : ℕ) : Prop :=
  ∃ A Δ : Mat, (∀ s, s ∈ Submodule.span F S ↔ s 1 = A *ᵥ s 0) ∧
    (∀ s, s ∈ Submodule.span F T ↔ s 1 = (A+Δ) *ᵥ s 0) ∧ Congruent (form k) (J * (1+Δ))

theorem no_label [FiniteDimensional K E] [IsGalois K E] (hn : ¬ R.Split)
    {S : Set (Fiber 2)} (hs : S ⊆ {s | R.possible s}) (T : Set (Fiber 2)) (k : ℕ) :
    ¬ HasLabel S T k := by
  rintro ⟨A,_,h,_⟩
  exact hn (R.graph_forces_split hs A (fun s => (h s).mpr))

end Roots

end TwistCompatibility.Genus2.NonSplit
