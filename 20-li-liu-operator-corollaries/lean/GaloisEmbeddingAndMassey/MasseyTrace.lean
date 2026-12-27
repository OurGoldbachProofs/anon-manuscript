import GaloisEmbeddingAndMassey.MasseySystems
import GaloisEmbeddingAndMassey.TameTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Dwyer Cohomology TameTrace Finset

variable {G F : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [Field F] [Finite F]

theorem adjacent_closed {n : ℕ} (hn : 0 < n) {A : Family G F n} (ha : Valid A)
    (i j : Idx n) (h : j.val = i.val + 1) : Closed (entry A i j) := by
  have no : ¬(i = 0 ∧ j = last n) := by
    rintro ⟨rfl,rfl⟩
    change n+1 = 0+1 at h
    omega
  have e : Ioo i j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨ik,kj⟩ := mem_Ioo.mp hk
    unfold Idx at *
    omega
  unfold Closed
  rw [(coordinates A).mp ha i j (by unfold Idx at *; omega) no,chord,e,sum_empty]

theorem pair_equation {n : ℕ} {A : Family G F n} (ha : Valid A)
    (i j k : Idx n) (h : j.val = i.val + 1) (e : k.val = j.val + 1)
    (p : ¬(i = 0 ∧ k = last n)) :
    δ (entry A i k) = cup (entry A i j) (entry A j k) := by
  have one : Ioo i k = {j} := by
    ext a
    rw [mem_Ioo,mem_singleton]
    unfold Idx at *
    omega
  rw [(coordinates A).mp ha i k (by unfold Idx at *; omega) p,chord,one,sum_singleton]

omit [Group G] [ContinuousMul G] [Finite F] in
theorem three_chord {n : ℕ} (A : Family G F n) (i j k l : Idx n)
    (h : j.val = i.val + 1) (e : k.val = j.val + 1) (f : l.val = k.val + 1) :
    chord A i l = cup (entry A i j) (entry A j l) + cup (entry A i k) (entry A k l) := by
  have two : Ioo i l = {j,k} := by
    ext a
    rw [mem_Ioo,mem_insert,mem_singleton]
    unfold Idx at *
    omega
  rw [chord,two,sum_insert (by rw [mem_singleton]; unfold Idx at *; omega),sum_singleton]

omit [Group G] [ContinuousMul G] [Finite F] in
theorem four_chord (A : Family G F 3) :
    chord A 0 (last 3) = cup (entry A 0 1) (entry A 1 4) +
      cup (entry A 0 2) (entry A 2 4) + cup (entry A 0 3) (entry A 3 4) := by
  have h : Ioo (0 : Idx 3) (last 3) = {1,2,3} := by decide
  rw [chord,h,sum_insert (by decide),sum_insert (by decide),sum_singleton,add_assoc]
  rfl

theorem third_entry {A : Family G F 3} (ha : Valid A) :
    δ (entry A 0 3) = cup (entry A 0 1) (entry A 1 3) + cup (entry A 0 2) (entry A 2 3) := by
  rw [(coordinates A).mp ha 0 3 (by decide) (by decide)]
  exact three_chord A 0 1 2 3 rfl rfl rfl

/-- A witness in one defining system excludes zero over all defining systems,
even without a global cup-product hypothesis. -/
theorem tame_triple {y t : G} {q : ℕ} (tame : y*t = t^q*y) (hq : (q:F) = 1)
    (h₂ : (q.choose 2 : F) = 0) (hy : First y F)
    {A : Family G F 2} (ha : Valid A)
    (at₀ : entry A 0 1 t = 0) (ct : entry A 2 3 t = 1)
    (nonzero : entry A 0 2 y ≠ 0) :
    (product A).Nonempty ∧ 0 ∉ product A := by
  refine ⟨⟨_,self_mem ha⟩,?_⟩
  rintro ⟨B,hb,adj,e⟩
  have E := (lifts_iff hb).mp ((lift_criterion hb).mpr e.symm)
  change Exact (chord B 0 3) at E
  rw [three_chord B 0 1 2 3 rfl rfl rfl] at E
  have U := pair_equation ha 0 1 2 rfl rfl (by decide)
  rw [adj 0 1 rfl,adj 1 2 rfl] at U
  rw [adj 0 1 rfl] at at₀
  rw [adj 2 3 rfl] at ct
  exact strict_triple tame hq h₂ hy (adjacent_closed (by decide) hb 0 1 rfl)
    (adjacent_closed (by decide) hb 2 3 rfl) at₀ ct U nonzero
    (entry B 0 2) (entry B 1 3) (pair_equation hb 0 1 2 rfl rfl (by decide)) E

/-- The degree-two test at the last prime handles repeated-index ambiguity
directly. It does not assume that all shorter products vanish everywhere. -/
theorem tame_four {y t : G} {q : ℕ} (tame : y*t = t^q*y) (hq : (q:F) = 1)
    (h₂ : (q.choose 2 : F) = 0) (hy : First y F) (hy' : Second y F)
    {A : Family G F 3} (ha : Valid A)
    (at₀ : entry A 0 1 t = 0) (ct₀ : entry A 2 3 t = 0) (dt : entry A 3 4 t = 1)
    (nonzero : entry A 0 3 y ≠ 0) :
    (product A).Nonempty ∧ 0 ∉ product A := by
  refine ⟨⟨_,self_mem ha⟩,?_⟩
  rintro ⟨B,hb,adj,e⟩
  have E := (lifts_iff hb).mp ((lift_criterion hb).mpr e.symm)
  rw [four_chord] at E
  have U := pair_equation ha 0 1 2 rfl rfl (by decide)
  have V := pair_equation ha 1 2 3 rfl rfl (by decide)
  have W := third_entry ha
  rw [adj 0 1 rfl,adj 1 2 rfl] at U
  rw [adj 1 2 rfl,adj 2 3 rfl] at V
  rw [adj 0 1 rfl,adj 2 3 rfl] at W
  rw [adj 0 1 rfl] at at₀
  rw [adj 2 3 rfl] at ct₀
  rw [adj 3 4 rfl] at dt
  exact strict_four tame hq h₂ hy hy' (adjacent_closed (by decide) hb 0 1 rfl)
    (adjacent_closed (by decide) hb 1 2 rfl) (adjacent_closed (by decide) hb 2 3 rfl)
    (adjacent_closed (by decide) hb 3 4 rfl) at₀ ct₀ dt U V W nonzero
    (entry B 0 2) (entry B 1 3) (entry B 2 4) (entry B 0 3) (entry B 1 4)
    (pair_equation hb 0 1 2 rfl rfl (by decide)) (pair_equation hb 1 2 3 rfl rfl (by decide))
    (pair_equation hb 2 3 4 rfl rfl (by decide)) (third_entry hb) E


end Massey
end GaloisEmbeddingAndMassey
