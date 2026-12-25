import TwistCompatibility.Elliptic.Compatibility
import TwistCompatibility.Elliptic.Representatives

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]

/-- Complete the matrix of retained columns by reinstating the q column.
The index none is the row or column of q. -/
def complete (C : ι → Option ι → Bit) : Matrix (Option ι) (Option ι) Bit :=
  Matrix.of fun j i => match i with
    | none => ∑ k, C k j
    | some k => C k j

theorem row_sum (C : ι → Option ι → Bit) (j : Option ι) :
    ∑ i, complete C j i = 0 := by
  rw [Fintype.sum_option]
  exact CharTwo.add_self_eq_zero _

theorem rank_complete (C : ι → Option ι → Bit) :
    (complete C).rank = finrank Bit (span Bit (Set.range C)) := by
  rw [← rank_transpose, rank_eq_finrank_span_row]
  refine congrArg (fun V : Submodule Bit (Option ι → Bit) => finrank Bit V) ?_
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨j|j,rfl⟩
    · have he : (complete C)ᵀ.row none = ∑ j, C j := by
        ext i
        simp [complete, Finset.sum_apply]
      rw [he]
      exact Submodule.sum_mem _ fun j _ => subset_span (Set.mem_range_self j)
    · exact subset_span (Set.mem_range_self j)
  · refine span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨some j,rfl⟩

theorem full_iff (C : ι → Option ι → Bit) :
    (complete C).rank = Fintype.card ι ↔ LinearIndependent Bit C := by
  rw [rank_complete, linearIndependent_iff_card_eq_finrank_span, eq_comm]
  rfl

/-- Shared columns can be made singletons before applying the criterion. -/
theorem rankHall_iff (C : ι → Finset (Option ι → Bit)) :
    (∃ v, (∀ i, v i ∈ C i) ∧ (complete v).rank = Fintype.card ι) ↔ RankHall Bit C := by
  simp_rw [full_iff]
  exact linearSDR C

variable [DecidableEq ι]

/-- The sum of all projected binary determinants is the determinant of the
sum in each column. This is multilinearity, also valid for an empty family. -/
theorem binary_det {V : Type} [AddCommGroup V] [Module Bit V]
    (f : V →ₗ[Bit] (ι → Bit)) (a b : ι → V)
    (h : (Matrix.of (f ∘ a + f ∘ b)).det ≠ 0) :
    ∃ S : Finset ι, LinearIndependent Bit (S.piecewise a b) := by
  change detRowAlternating (f ∘ a + f ∘ b) ≠ 0 at h
  rw [AlternatingMap.map_add_univ] at h
  obtain ⟨S,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨S,LinearIndependent.of_comp f ?_⟩
  have he : f ∘ S.piecewise a b = S.piecewise (f ∘ a) (f ∘ b) := by
    ext i j
    simp [Finset.piecewise,apply_ite f]
  rw [he]
  exact linearIndependent_rows_of_det_ne_zero
    (A := Matrix.of (S.piecewise (f ∘ a) (f ∘ b))) hs

theorem no_two (v : ι → Bit → Option ι → Bit)
    (h : ∀ i j, v i 0 (some j) + v i 1 (some j) = if i = j then 1 else 0) :
    ∃ z : ι → Bit, (complete (fun i => v i (z i))).rank = Fintype.card ι := by
  let f := LinearMap.funLeft Bit Bit (@some ι)
  have hm : Matrix.of (f ∘ (fun i => v i 0) + f ∘ (fun i => v i 1)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  obtain ⟨S,hs⟩ := binary_det f (fun i => v i 0) (fun i => v i 1) (by rw [hm,det_one]; exact one_ne_zero)
  refine ⟨fun i => if i ∈ S then 0 else 1, (full_iff _).mpr ?_⟩
  convert hs using 1
  funext i
  simp [Finset.piecewise,apply_ite (v i)]

def withFixed {V : Type} (a : ι → V) (b : V) : Option ι → V
  | none => b
  | some i => a i

def project (ℓ : (Option (Option ι) → Bit) →ₗ[Bit] Bit) :
    (Option (Option ι) → Bit) →ₗ[Bit] (Option ι → Bit) :=
  { toFun := fun x => withFixed (fun i => x (some (some i))) (ℓ x)
    map_add' := by intro x y; ext (_|i) <;> simp [withFixed]
    map_smul' := by intro a x; ext (_|i) <;> simp [withFixed] }

theorem triangular (M : Matrix (Option ι) (Option ι) Bit)
    (h₀ : M none none = 1)
    (h₁ : ∀ i j, M (some i) j = if some i = j then 1 else 0) : M.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y h
  have he (i) : x (some i) = y (some i) := by
    simpa [mulVec,dotProduct,h₁,ite_mul] using congrFun h (some i)
  ext (_|i)
  · simpa [mulVec,dotProduct,Fintype.sum_option,h₀,he] using congrFun h none
  · exact he i

theorem with_two (v : ι → Bit → Option (Option ι) → Bit) (d : Option (Option ι) → Bit)
    (h : ∀ i j, v i 0 (some (some j)) + v i 1 (some (some j)) = if i = j then 1 else 0)
    (ℓ : (Option (Option ι) → Bit) →ₗ[Bit] Bit) (hd : ℓ d = 1)
    (hl : ∀ i, ℓ (v i 0) + ℓ (v i 1) = 0) :
    ∃ z : ι → Bit, (complete (withFixed (fun i => v i (z i)) d)).rank =
      Fintype.card (Option ι) := by
  let a := withFixed (fun i => v i 0) d
  let b := withFixed (fun i => v i 1) 0
  let f := project ℓ
  have ht : (Matrix.of (f ∘ a + f ∘ b)).det ≠ 0 := by
    apply triangular
    · change ℓ d + ℓ 0 = 1
      rw [map_zero,add_zero,hd]
    · rintro i (_|j)
      · simp [f,a,b,project,withFixed,hl]
      · simp [f,a,b,project,withFixed,h]
  obtain ⟨S,hs⟩ := binary_det f a b ht
  have hs₀ : none ∈ S := by
    by_contra hn
    apply hs.ne_zero none
    simp [Finset.piecewise,hn,b,withFixed]
  refine ⟨fun i => if some i ∈ S then 0 else 1, (full_iff _).mpr ?_⟩
  convert hs using 1
  funext i
  rcases i with _|i
  · simp [a,Finset.piecewise,hs₀,withFixed]
  · simp [a,b,Finset.piecewise,withFixed,apply_ite (v i)]

end TwistCompatibility.Elliptic.Redei
