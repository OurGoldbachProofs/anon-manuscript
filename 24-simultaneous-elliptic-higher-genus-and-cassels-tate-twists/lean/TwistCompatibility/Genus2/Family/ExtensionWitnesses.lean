import TwistCompatibility.Genus2.Family.ExtensionOperators
import TwistCompatibility.Genus2.Family.ExtensionCounts
import TwistCompatibility.Genus2.Family.ExtensionEvaluation
import TwistCompatibility.Genus2.Family.ExtensionPrime
import TwistCompatibility.Genus2.Family.ExtensionTuples

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Extension

local notation "𝕂" => GaloisField 2 2

/-- The three full matrices use the sign, dyadic class and increasing odd places.
The integer 2 at a graph coordinate denotes ω. -/
theorem witnesses :
    ∃ ω : 𝕂, ω^2 = 1 + ω ∧ digit ω 2 = ω ∧
      (extensionMatrix ω 20 (select gFamily [0,1,0,1,2])).rank = 20 ∧
      (extensionMatrix ω 20 (select fFamily [0,1,0,2,2])).rank = 20 ∧
      (extensionMatrix ω 24 (select tripleFamily [0,1,0,2,2,0])).rank = 24 := by
  obtain ⟨ω,hw,hg,hf⟩ := extension_witnesses
  refine ⟨ω,hw,?_,?_,?_,omega_rank ω hw _ _ named_rows.2.2.2.1 named_rows.2.2.2.2⟩
  · change 0+ω = ω
    rw [zero_add]
  · rw [named_rows.1,hg]
  · rw [named_rows.2.1,hf]

def profile (ω : 𝕂) (n : ℕ) (c : Choices) : ℕ × ℕ × ℕ :=
  ((ranks ω n c).length,(ranks ω n c).count n,(ranks ω n (ends c)).count n)

/-- Total tuples, full-rank tuples, full-rank tuples using only binary graph choices. -/
theorem full_profiles {ω : 𝕂} (hw : ω^2 = 1+ω) :
    profile ω 20 gFamily = (128,8,0) ∧
    profile ω 20 fFamily = (256,16,0) ∧
    profile ω 24 tripleFamily = (1024,48,0) := by
  obtain ⟨hg,hf,ht,_,_,lg,lf,lt⟩ := input_sizes
  obtain ⟨bg,bf,bt,eg,ef,et⟩ := binary_checks
  have len (n : ℕ) (c : Choices) : (ranks ω n c).length = (systems c).length :=
    List.length_map _
  unfold profile
  rw [len,len,len,lg,lf,lt,tally_exact hw hg,tally_exact hw hf,tally_exact hw ht,
    tally_exact hw bg,tally_exact hw bf,tally_exact hw bt,eg,ef,et,g_count,f_count,triple_count]
  exact ⟨rfl,rfl,rfl⟩

/-- Original binary charts, before changing the endpoint bases. -/
theorem binary_nullities :
    ((List.range 64).map (reduced CurveG.model CurveG.charts)).count 0 = 0 ∧
    ((List.range 64).map (reduced CurveF.model CurveF.charts)).count 0 = 0 ∧
    ((List.range 128).map CurveF.Triple.localValue).count 0 = 0 := by
  rw [CurveG.descent.ranks,CurveF.descent.ranks,CurveF.Triple.ranks]
  decide +kernel

theorem small_profiles {ω : 𝕂} (hw : ω^2 = 1+ω) :
    smallProfile (nullities ω 20 hFamily) = (512,330,180,2,true) ∧
    smallProfile (nullities ω 20 dFamily) = (512,348,130,32,true) := by
  obtain ⟨_,_,_,hh,hd,_⟩ := input_sizes
  rw [fast_exact hw hh,fast_exact hw hd]
  exact ⟨h_count,d_count⟩

theorem least_of_profile {l : List ℕ} {a b c : ℕ}
    (h : smallProfile l = (512,a,b,c,true)) (ha : 0 < a) :
    IsLeast {k | k ∈ l} 2 := by
  simp only [smallProfile,Prod.mk.injEq,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨List.count_pos_iff.mp (h.2.1.symm ▸ ha),fun _ hk => h.2.2.2.2 _ hk⟩

theorem no_escape {ω : 𝕂} (hw : ω^2 = 1+ω) :
    IsLeast {k | k ∈ nullities ω 20 hFamily} 2 ∧
    IsLeast {k | k ∈ nullities ω 20 dFamily} 2 :=
  ⟨least_of_profile (small_profiles hw).1 (by decide),
   least_of_profile (small_profiles hw).2 (by decide)⟩

end TwistCompatibility.Genus2.Curves.Extension
