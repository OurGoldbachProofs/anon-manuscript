import CondensedZenith.LowerDirection

/-! Only sign-normalized directions with no allowed disjoint partition are needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

def active (x : Vec) := Finset.univ.filter fun i => x i ≠ 0
def firstPositive (x : Vec) := ∀ i, (∀ j < i, x j = 0) → 0 ≤ x i
def admitted (S : Vec → Prop) (x : Vec) := S x ∨ S (-x)
def disjointAxes (x y : Vec) := ∀ i, x i = 0 ∨ y i = 0
def partitioned (S : Vec → Prop) (x : Vec) :=
  ∃ u v : Vec, u ≠ 0 ∧ v ≠ 0 ∧ admitted S u ∧ admitted S v ∧ disjointAxes u v ∧ x = u + v
def atomRay (S : Vec → Prop) (x : Vec) :=
  x ≠ 0 ∧ firstPositive x ∧ admitted S x ∧ ¬ partitioned S x

variable {x y u v : Vec} {S : Vec → Prop} {P : Mat} {q : ℝ}

lemma chooseSign (x : Vec) : firstPositive x ∨ firstPositive (-x) := by
  by_cases h : firstPositive x
  · exact Or.inl h
  unfold firstPositive at h
  push Not at h
  obtain ⟨i,hi,hi'⟩ := h
  right
  intro j hj
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · have hh := hj i hlt
    simp [hi'.ne] at hh
  · exact neg_nonneg.mpr hi'.le
  simp [hi j hgt]

lemma smallerAxes (h : disjointAxes u v) (hn : v ≠ 0) : active u ⊂ active (u+v) := by
  have ex : ∃ i, v i ≠ 0 := by
    by_contra! bad
    exact hn (funext bad)
  obtain ⟨j,hj⟩ := ex
  have h₀ := (h j).resolve_right hj
  constructor
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    simp [active,(h i).resolve_left hi',hi']
  intro he
  have hj' : j ∈ active (u+v) := by simp [active,h₀,hj]
  exact (mem_filter.mp (he hj')).2 h₀

lemma addDisjoint (h : disjointAxes u v)
    (hu : |probe P u y| ≤ q * bill u y) (hv : |probe P v y| ≤ q * bill v y) :
    |probe P (u+v) y| ≤ q * bill (u+v) y := by
  have ea (i : I) : |u i + v i| = |u i| + |v i| := by
    rcases h i with he|he <;> simp [he]
  have ep : probe P (u+v) y = probe P u y + probe P v y := by
    simp [probe,add_mul,mul_add,sum_add_distrib]
  have eb : bill (u+v) y = bill u y + bill v y := by
    simp only [priceExpansion,Pi.add_apply,ea,add_mul,mul_add,sum_add_distrib]
  rw [ep,eb,mul_add]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

lemma reverseAxis (h : |probe P (-x) y| ≤ q * bill (-x) y) :
    |probe P x y| ≤ q * bill x y := by
  simpa [probe,priceExpansion,sum_neg_distrib] using h

lemma testAtoms (h : ∀ a, atomRay S a → |probe P a y| ≤ q * bill a y)
    (hx : S x) : |probe P x y| ≤ q * bill x y := by
  suffices ∀ s : Finset I, ∀ a : Vec, active a = s → admitted S a →
      |probe P a y| ≤ q * bill a y from this _ _ rfl (Or.inl hx)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have test (a : Vec) (ha : active a = s) (hr : admitted S a) (hn : a ≠ 0)
        (ho : firstPositive a) : |probe P a y| ≤ q * bill a y := by
      by_cases hd : partitioned S a
      · obtain ⟨u,v,hu,hv,hu',hv',he,rfl⟩ := hd
        have hs : active u ⊂ s := ha ▸ smallerAxes he hv
        have ht : active v ⊂ s := by
          rw [← ha,add_comm]
          exact smallerAxes (fun i => (he i).symm) hu
        exact addDisjoint he (ih _ hs _ rfl hu') (ih _ ht _ rfl hv')
      exact h a ⟨hn,ho,hr,hd⟩
    intro a ha hr
    by_cases hn : a = 0
    · simp [hn,probe,priceExpansion]
    rcases chooseSign a with ho|ho
    · exact test a ha hr hn ho
    have hs : active (-a) = s := by simpa [active] using ha
    have ht : admitted S (-a) := by simpa [admitted,or_comm] using hr
    exact reverseAxis (test _ hs ht (neg_ne_zero.mpr hn) ho)

def atomChecks (R : Region) (z : Test) :=
  ∀ k u v, atomRay (R k false) u → atomRay (R k true) v →
    |probe (multiplier z k) u v| ≤ z.coeff k * bill u v

theorem primitiveAuthorized {R : Region} {z : Test} (h : atomChecks R z) :
    authorized R z := by
  intro k u v hu hv
  refine (le_abs_self _).trans (testAtoms ?_ hu)
  intro a ha
  rw [probeSwap,billSwap]
  apply testAtoms _ hv
  intro b hb
  rw [← probeSwap,← billSwap]
  exact h k a b ha hb

end CondensedZenith.Anisotropic
