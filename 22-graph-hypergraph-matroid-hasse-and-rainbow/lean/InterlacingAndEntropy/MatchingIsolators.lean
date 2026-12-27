module
public import InterlacingAndEntropy.MatchingTetrahedron
public import InterlacingAndEntropy.MatchingCube
public import InterlacingAndEntropy.MatchingPetersen
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Complex Polynomial
open scoped Real


open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

variable {n : ℕ}

/-- Positive isolating intervals with both signs and all complex roots accounted for. -/
def Isolates (l u : Fin n → ℝ) : Prop := ∃ y : Fin n → ℝ,
  (∀ i, y i ∈ Set.Icc (l i) (u i)) ∧ (∀ i, 0 < y i) ∧ StrictMono y ∧
  ∀ z : ℂ, (poly G univ).IsRoot z ↔ ∃ i, z = ↑(y i) ∨ z = -↑(y i)

theorem isolate (l u : Fin n → ℝ)
    (hd : Fintype.card V = n+n)
    (hp : ∀ i, 0 < l i) (hle : ∀ i, l i ≤ u i) (hsep : ∀ i j, i < j → u i < l j)
    (he : ∀ x : ℝ, value G univ (-x) = value G univ x)
    (hs : ∀ i, value G univ (l i) * value G univ (u i) ≤ 0) :
    Isolates G l u := by
  classical
  let p : ℝ[X] := poly G univ
  have hsign (i : Fin n) : p.eval (l i) * p.eval (u i) ≤ 0 := by
    simpa only [p,eval_poly] using hs i
  have hh (i : Fin n) : ∃ y ∈ Set.Icc (l i) (u i), p.eval y = 0 := by
    rcases mul_nonpos_iff.mp (hsign i) with h|h
    · exact intermediate_value_Icc' (hle i) p.continuous.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Icc (hle i) p.continuous.continuousOn h
  choose y hy hy' using hh
  have hpos : ∀ i, 0 < y i := fun i => (hp i).trans_le (hy i).1
  have hinc : StrictMono y := fun i j hij =>
    (hy i).2.trans_lt ((hsep i j hij).trans_le (hy j).1)
  refine ⟨y,hy,hpos,hinc,?_⟩
  let a := fun i => (y i : ℂ)
  let b := fun i => -(y i : ℂ)
  let S := univ.image a ∪ univ.image b
  have hmem (z : ℂ) : z ∈ S ↔ ∃ i, z = ↑(y i) ∨ z = -↑(y i) := by
    simp [S,a,b,exists_or,eq_comm]
  have hd' : Disjoint (univ.image a) (univ.image b) := by
    rw [disjoint_left]
    intro z ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,e⟩ := mem_image.mp hb
    have hn := congrArg Complex.re e
    simp [a,b] at hn
    linarith [hpos i,hpos j]
  have hcard : #S = n+n := by
    have ia : Function.Injective a := Complex.ofReal_injective.comp hinc.injective
    have ib : Function.Injective b := neg_injective.comp ia
    rw [card_union_of_disjoint hd',card_image_of_injective _ ia,card_image_of_injective _ ib]
    simp
  let q : ℂ[X] := poly G univ
  have hmq : q ≠ 0 := (monic_degree G univ).1.ne_zero
  have hi : S ⊆ q.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset,mem_roots hmq,IsRoot.def]
    obtain ⟨i,hi⟩ := (hmem z).mp hz
    have hr := hy' i
    rw [show p = poly G univ from rfl,eval_poly] at hr
    have hreal (t : ℝ) (h : value G univ t = 0) : q.eval (t:ℂ) = 0 := by
      rw [show q = poly G univ from rfl,eval_poly]
      exact (map_value G univ ofRealHom t).symm.trans (by rw [h,map_zero])
    rcases hi with rfl|rfl
    · exact hreal _ hr
    rw [← ofReal_neg]
    exact hreal _ ((he _).trans hr)
  have heq : S = q.roots.toFinset := by
    apply eq_of_subset_of_card_le hi
    apply (Multiset.toFinset_card_le _).trans
    rw [show q = poly G univ from rfl,roots_card,card_univ,hd,hcard]
  intro z
  rw [← hmem,heq, Multiset.mem_toFinset,mem_roots hmq]

theorem tetrahedron_roots :
    Isolates tetrahedron ![7/10, 23/10] ![8/10, 24/10] := by
  apply isolate
  · decide
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro x; rw [tetrahedron_value,tetrahedron_value]; ring
  · intro i; fin_cases i <;> norm_num [tetrahedron_value]

theorem cube_roots :
    Isolates cube ![5/10, 11/10, 19/10, 25/10] ![6/10, 12/10, 20/10, 26/10] := by
  apply isolate
  · decide
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro x; rw [cube_value,cube_value]; ring
  · intro i; fin_cases i <;> norm_num [cube_value]

theorem petersen_roots :
    Isolates petersen ![2/10, 1, 16/10, 20/10, 26/10] ![3/10, 1, 17/10, 21/10, 27/10] := by
  apply isolate
  · decide
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro x; rw [petersen_value,petersen_value]; ring
  · intro i; fin_cases i <;> norm_num [petersen_value]

end InterlacingAndEntropy.Matching
