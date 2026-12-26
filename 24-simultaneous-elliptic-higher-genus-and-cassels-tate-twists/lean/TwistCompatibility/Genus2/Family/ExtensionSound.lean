import TwistCompatibility.Genus2.Family.ExtensionRank
import TwistCompatibility.Genus2.Family.ExtensionElimination

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Extension

open Module
local notation "𝕂" => GaloisField 2 2

theorem double_size (n : ℕ) (m : List ℕ) : (doubleRows n m).length = 2*m.length := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    unfold doubleRows at *
    simp only [List.flatMap_cons,List.length_append, List.length_cons,List.length_nil,ih]
    omega

theorem double_mem (n x : ℕ) (m : List ℕ) :
    x ∈ doubleRows n m ↔ x ∈ m ++ m.map (timesOmega n) := by
  simp [doubleRows,List.mem_flatMap,or_iff_not_imp_left]
  grind

theorem double_rank {n : ℕ} {m : List ℕ} (hb : ∀ x ∈ m, x < 2^(2*n)) :
    rank (doubleRows n m) = rankFour n m := by
  have ht : ∀ x ∈ m ++ m.map (timesOmega n), x < 2^(2*n) := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hb x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact omega_bound (hb y hy)
  rw [rankFour, rank_span _ _ ht, rank_span (2*n) _ (fun x h => ht x ((double_mem _ _ _).mp h))]
  have hs : {x | x ∈ doubleRows n m} = {x | x ∈ m ++ m.map (timesOmega n)} :=
    Set.ext (fun x => double_mem n x m)
  rw [rowSpace,rowSpace,hs]

theorem systems_double (n : ℕ) (c : Choices) :
    systems (changeRows (doubleRows n) c) = (systems c).map (doubleRows n) :=
  systems_change _ rfl (fun _ _ => List.flatMap_append) _

def nullities (ω : 𝕂) (n : ℕ) (c : Choices) : List ℕ :=
  (systems c).map fun m => finrank 𝕂 (LinearMap.ker (extensionMatrix ω n m).mulVecLin)

def ranks (ω : 𝕂) (n : ℕ) (c : Choices) : List ℕ :=
  (systems c).map fun m => (extensionMatrix ω n m).rank

theorem size_of_check {n : ℕ} {c : Choices} (hc : check n c = true)
    {m : List ℕ} (hm : m ∈ systems c) : m.length = n ∧ ∀ x ∈ m, x < 2^(2*n) := by
  have ht := List.all_eq_true.mp hc m hm
  simpa only [sizeOK,Bool.and_eq_true,beq_iff_eq,bounded_spec] using ht

theorem fast_exact {ω : 𝕂} (hw : ω^2 = 1+ω) {n : ℕ} {c : Choices}
    (hc : check n c = true) : nullities ω n c = fast n c := by
  have hl : c.length = (changeRows (doubleRows n) c).length := by simp [changeRows]
  unfold fast nullities
  rw [hl, branches_rank, systems_double, List.map_map, List.map_map]
  apply List.map_congr_left
  intro m hm
  have hb := (size_of_check hc hm).2
  dsimp only [Function.comp_def]
  rw [double_rank hb, rank_exact hw hb]
  have h := (extensionMatrix ω n m).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at h
  change (extensionMatrix ω n m).rank + _ = _ at h
  omega

theorem tally_exact {ω : 𝕂} (hw : ω^2 = 1+ω) {n : ℕ} {c : Choices}
    (hc : check n c = true) : (ranks ω n c).count n = tally n c := by
  have hl : c.length = (changeRows (doubleRows n) c).length := by simp [changeRows]
  unfold tally ranks
  rw [hl,countFull_eq,systems_double,List.count_eq_countP,List.countP_map,List.countP_map]
  apply List.countP_congr
  intro m hm
  obtain ⟨h,hb⟩ := size_of_check hc hm
  simp only [Function.comp_def,independent,beq_iff_eq,double_size,h,double_rank hb,rank_exact hw hb]
  omega

end TwistCompatibility.Genus2.Curves.Extension
