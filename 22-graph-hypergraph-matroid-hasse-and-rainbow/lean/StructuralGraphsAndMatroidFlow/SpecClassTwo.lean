module

public import StructuralGraphsAndMatroidFlow.SpecExamples
public import StructuralGraphsAndMatroidFlow.ColrSharpness

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

/-- At a cubic vertex the incoming rim, spoke and outgoing rim use distinct colors. -/
def triple (x a y : ℕ) : Prop := x < 3 ∧ a < 3 ∧ y < 3 ∧ x ≠ a ∧ a ≠ y ∧ y ≠ x

lemma triple.forced {x a y : ℕ} (h : triple x a y) : 3 - x - a = y := by
  unfold triple at h
  omega

/-- Start with a chosen incoming color and propagate along the rim in order. -/
abbrev circuit (a b c d e x : ℕ) : Prop :=
  let y := 3 - x - a
  let z := 3 - y - b
  let w := 3 - z - c
  let v := 3 - w - d
  x ≠ a ∧ y ≠ b ∧ z ≠ c ∧ w ≠ d ∧ v ≠ e ∧ 3 - v - e = x

lemma propagate {a b c d e x y z w v : ℕ}
    (h₁ : triple x a y) (h₂ : triple y b z) (h₃ : triple z c w)
    (h₄ : triple w d v) (h₅ : triple v e x) : circuit a b c d e x := by
  simp only [circuit, h₁.forced, h₂.forced, h₃.forced, h₄.forced, h₅.forced]
  exact ⟨h₁.2.2.2.1, h₂.2.2.2.1, h₃.2.2.2.1, h₄.2.2.2.1, h₅.2.2.2.1, trivial⟩

set_option maxHeartbeats 1800000 in
theorem incompatibleCircuits :
    ∀ a b c d e x y : Fin 3, ¬ (circuit a b c d e x ∧ circuit a c e b d y) := by
  decide +kernel

variable {f : Fin 5 × Bool → Fin 5 × Bool → ℕ}

lemma distinctAt (h : EdgeColors petersen 3 f) (u x a y : Fin 5 × Bool)
    (h1 : petersen.Adj u x) (h2 : petersen.Adj u a) (h3 : petersen.Adj u y)
    (hx : x ≠ a) (ha : a ≠ y) (hy : y ≠ x) : triple (f x u) (f u a) (f u y) := by
  rw [h.1 x u h1.symm]
  exact ⟨h.2.1 _ _ h1, h.2.1 _ _ h2, h.2.1 _ _ h3,
    fun e => hx (h.2.2 _ _ _ h1 h2 e), fun e => ha (h.2.2 _ _ _ h2 h3 e),
    fun e => hy (h.2.2 _ _ _ h3 h1 e)⟩

lemma outerStep (h : EdgeColors petersen 3 f) (i : Fin 5) :
    triple (f (i-1,false) (i,false)) (f (i,false) (i,true)) (f (i,false) (i+1,false)) := by
  apply distinctAt h <;> revert i <;> decide

lemma innerStep (h : EdgeColors petersen 3 f) (i : Fin 5) :
    triple (f (i-2,true) (i,true)) (f (i,false) (i,true)) (f (i,true) (i+2,true)) := by
  have he : ∀ j : Fin 5, petersen.Adj (j,false) (j,true) := by decide
  rw [h.1 _ _ (he i)]
  apply distinctAt h <;> revert i <;> decide

theorem petersenNotThree : ¬ ∃ c, EdgeColors petersen 3 c := by
  rintro ⟨c, hc⟩
  let a (i : Fin 5) : Fin 3 := ⟨c (i,false) (i,true), (outerStep hc i).2.1⟩
  let x : Fin 3 := ⟨c (4,false) (0,false), (outerStep hc 0).1⟩
  let y : Fin 3 := ⟨c (3,true) (0,true), (innerStep hc 0).1⟩
  apply incompatibleCircuits (a 0) (a 1) (a 2) (a 3) (a 4) x y
  exact ⟨propagate (outerStep hc 0) (outerStep hc 1) (outerStep hc 2)
    (outerStep hc 3) (outerStep hc 4), propagate (innerStep hc 0) (innerStep hc 2)
    (innerStep hc 4) (innerStep hc 1) (innerStep hc 3)⟩

theorem petersenClassTwo : petersen.maxDegree = 3 ∧
    (∃ c, EdgeColors petersen 4 c) ∧ (∀ d, (∃ c, EdgeColors petersen d c) → 4 ≤ d) := by
  have he := petersenMoore.1.maxDegree_eq
  have hv := vizing petersen
  rw [he] at hv
  refine ⟨he, hv, ?_⟩
  rintro d ⟨c, hc⟩
  by_contra! hd
  exact petersenNotThree ⟨c, hc.1, fun u v ha => (hc.2.1 u v ha).trans_le (by omega), hc.2.2⟩

theorem petersenChromaticIndex : petersen.lineGraph.chromaticNumber = 4 := by
  change petersen.lineGraph.chromaticNumber = (↑(3 : ℕ) + 1)
  exact chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨lineGraph_colorable.mpr petersenClassTwo.2.1, fun h => petersenNotThree (lineGraph_colorable.mp h)⟩

end Spectral
end StructuralGraphsAndMatroidFlow
