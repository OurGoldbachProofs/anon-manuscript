import AlgebraicLifting.Core.IsolatedBound
import AlgebraicLifting.Core.Selection
import AlgebraicLifting.Core.GenericSlice

/-!
# A degree bound from active equations

Reserve a set of rows for fixed equations. In each remaining row take a
generic linear combination from its menu. At any generic point specializing
to a point being counted, each active row recovers one coefficient.
-/
noncomputable section
namespace AlgebraicLifting.Core
open MvPolynomial IntermediateField
variable {A B K S : Type} [Field K]

theorem value_mem_coordinates {E : Type} [Field E] [Algebra K E] (t : A → E)
    (f : MvPolynomial A K) : aeval t f ∈ adjoin K (Set.range t) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ _
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul_X _ i ha =>
    rw [map_mul,aeval_X]
    exact mul_mem ha (subset_adjoin _ _ (Set.mem_range_self _))

theorem degree_map_bound {L : Type} [Field L] (e : K →+* L) (f : MvPolynomial A K) :
    (MvPolynomial.map e f).totalDegree ≤ f.totalDegree := by
  apply Finset.sup_le
  exact fun d h => le_totalDegree (support_map_subset _ _ h)

variable [Fintype A] [Fintype B] [Fintype S]

theorem activeBound (s : Finset A) (g : A → MvPolynomial A K)
    (f : A → B → MvPolynomial A K) (D : A → ℕ)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ D i)
    (hf : ∀ i ∉ s, ∀ j, (f i j).totalDegree ≤ D i)
    (x : S → A → K) (hx : Function.Injective x)
    (hz : ∀ u, (∀ i ∈ s, eval (x u) (g i) = 0) ∧
      (∀ i ∉ s, ∀ j, eval (x u) (f i j) = 0))
    (hi : ∀ u (E : Type) [Field E] [Algebra K E] (t : A → E),
      (∀ i ∈ s, aeval t (g i) = 0) →
      (∀ a : MvPolynomial A K, aeval t a = 0 → eval (x u) a = 0) →
      ∃ G : Finset A, (∀ i ∈ G, i ∉ s ∧ ∃ j, aeval t (f i j) ≠ 0) ∧
        Algebra.trdeg K (adjoin K (Set.range t)) ≤ (G.card : Cardinal)) :
    Fintype.card S ≤ ∏ i, D i := by
  classical
  obtain ⟨L,hL,aL,c,hc,hgen⟩ := genericFamily K (A × B)
  let e := algebraMap K L
  let F (i) := if i ∈ s then MvPolynomial.map e (g i)
    else ∑ j, C (c (i,j)) * MvPolynomial.map e (f i j)
  have hdeg (i) : (F i).totalDegree ≤ D i := by
    unfold F
    split
    · next h => exact (degree_map_bound _ _).trans (hg i h)
    · next h =>
      apply totalDegree_finsetSum_le
      intro j _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (degree_map_bound _ _).trans (hf i h j)
  let y (u) := e ∘ x u
  have hy : Function.Injective y := fun _ _ h => hx (funext fun i => e.injective (congrFun h i))
  refine isolatedBezout F D hdeg y hy ?_ ?_
  · intro u i
    unfold F y
    split
    · next h => rw [mapPoint,(hz u).1 i h,map_zero]
    · next h =>
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_mul,mapPoint,(hz u).2 i h j,map_zero,mul_zero]
  intro u E _ _ t ht hF hs
  let _ := Algebra.compHom E (algebraMap K L)
  let _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  have hfixed (i) (h : i ∈ s) : aeval t (g i) = 0 := by
    have hh := hF i
    simp only [F,h,↓reduceIte,e,aeval_map_algebraMap] at hh
    exact hh
  have hspec (a : MvPolynomial A K) (ha : aeval t a = 0) : eval (x u) a = 0 := by
    have hh := hs (MvPolynomial.map e a) (by rw [aeval_map_algebraMap]; exact ha)
    unfold y at hh
    rw [mapPoint] at hh
    exact e.injective (hh.trans (map_zero e).symm)
  obtain ⟨G,hG,hdim⟩ := hi u E t hfixed hspec
  let v (i j) := if i ∈ s then (0 : E) else aeval t (f i j)
  refine genericSlice c hc hgen t ht v ?_ ?_ G ?_ hdim
  · intro i j
    unfold v
    split
    · exact zero_mem _
    · exact value_mem_coordinates _ _
  · intro i
    by_cases h : i ∈ s
    · simp [v,h]
    · simpa only [F,v,h,↓reduceIte,map_sum,map_mul,aeval_C,e,aeval_map_algebraMap] using hF i
  intro i h
  obtain ⟨h',j,hj⟩ := hG i h
  exact ⟨j, by simpa [v,h'] using hj⟩

end AlgebraicLifting.Core
