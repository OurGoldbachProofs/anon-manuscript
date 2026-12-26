import TwistCompatibility.Genus2.DyadicH.Even

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
open PadicGeneral (Separated centered)
open Module
local notation "𝔽" => ZMod 2
variable {h d : ℚ_[2]}

def generators (D A : Cl2) : Fin 6 → Five :=
  ![origin D,minusRow D A,plusRow D A,mirror (minusRow D A),outer D,mirror (outer D)]

def table (D A : Cl2) := Submodule.span 𝔽 (Set.range (generators D A))

theorem table_le (s : Separated h) (hs : IsSquare h) (hv : FourDivides h) (d : ℚ_[2]) :
    table (cl2 d) (cl2 (1+h)) ≤ image (centered h) d := by
  apply Submodule.span_le.mpr
  have hm : minusRow (cl2 d) (cl2 (1+h)) ∈ image (centered h) d :=
    Submodule.subset_span (rows_iff.mpr ⟨_,minus_factors s hv d⟩)
  have ho : outer (cl2 d) ∈ image (centered h) d :=
    Submodule.subset_span (rows_iff.mpr ⟨_,outer_factors hv d⟩)
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact origin_mem s hs d
  · exact hm
  · exact Submodule.subset_span (rows_iff.mpr ⟨_,plus_factors hv d⟩)
  · exact mirror_mem s hs hm
  · exact ho
  exact mirror_mem s hs ho

/-- A linear projection to twelve bits. Independence after this projection
is sufficient, without a decoding assumption. -/
def word (v : Five) : ℕ :=
  code (v 0) ^^^ (code (v 1) <<< 3) ^^^ (code (v 2) <<< 6) ^^^ (code (v 3) <<< 9)

theorem word_add (v w : Five) : word (v+w) = word v ^^^ word w := by
  simp only [word,Pi.add_apply,code_add,Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem word_smul (c : 𝔽) (v : Five) : word (c • v) = c.val * word v := by
  rcases (by decide : ∀ a : 𝔽, a = 0 ∨ a = 1) c with rfl|rfl
  · rw [zero_smul,ZMod.val_zero,zero_mul]; rfl
  rw [one_smul,ZMod.val_one,one_mul]

theorem independent_of_test (v : Fin 6 → Five)
    (ht : ∀ a b c d e f : 𝔽,
      a.val*word (v 0) ^^^ (b.val*word (v 1) ^^^ (c.val*word (v 2) ^^^
        (d.val*word (v 3) ^^^ (e.val*word (v 4) ^^^ f.val*word (v 5))))) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) :
    LinearIndependent 𝔽 v := by
  rw [Fintype.linearIndependent_iff]
  intro l hl i
  have he := congrArg word hl
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,word_add,
    word_smul,show word 0 = 0 by rfl] at he
  have h := ht (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) he
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  exact h.2.2.2.2.2

set_option maxHeartbeats 2000000 in
theorem independent (D A : Cl2) (ha : A = 0 ∨ A = (0,0,1)) :
    LinearIndependent 𝔽 (generators D A) := by
  apply independent_of_test
  rcases ha with rfl|rfl <;> revert D <;> decide +kernel

theorem table_dimension (D A : Cl2) (ha : A = 0 ∨ A = (0,0,1)) :
    finrank 𝔽 (table D A) = 6 := by
  rw [table,finrank_span_eq_card (independent D A ha),Fintype.card_fin]

theorem exact_image (s : Separated h) (hs : IsSquare h) (hv : FourDivides h) (hd : d ≠ 0) :
    image (centered h) d = table (cl2 d) (cl2 (1+h)) := by
  have ht := table_le s hs hv d
  refine (Submodule.eq_of_le_of_finrank_eq ht (le_antisymm (Submodule.finrank_mono ht) ?_)).symm
  rw [table_dimension _ _ (offsets hv).2]
  exact rank_at_most_six s.inj hd

theorem dimension (s : Separated h) (hs : IsSquare h) (hv : FourDivides h) (hd : d ≠ 0) :
    finrank 𝔽 (image (centered h) d) = 6 := by
  rw [exact_image s hs hv hd,table_dimension _ _ (offsets hv).2]

theorem lagrangian (s : Separated h) (hs : IsSquare h) (hv : FourDivides h) (hd : d ≠ 0) :
    image (centered h) d = polar (image (centered h) d) :=
  (lagrangian_iff s.inj hd).mpr (dimension s hs hv hd)

theorem admissible (s : Separated h) (hs : IsSquare h) (hv : FourDivides h) (hd : d ≠ 0) :
    Family.Admissible (space (centered h) d) :=
  ⟨by rw [projection_dimension,dimension s hs hv hd],stable s hs d⟩

end TwistCompatibility.Genus2.DyadicH
