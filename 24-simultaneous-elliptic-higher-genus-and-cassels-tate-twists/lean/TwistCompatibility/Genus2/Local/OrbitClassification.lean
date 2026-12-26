import TwistCompatibility.Genus2.Local.OrbitCensus

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

theorem ranks_of_pencil {N : Mat} (hn : N^2 = 0) :
    N.rank ≤ 2 ∧ (1 + N).rank = 4 := by
  have hr := Matrix.rank_mul_ge N N
  rw [←sq,hn,Matrix.rank_zero,Fintype.card_fin] at hr
  have hi : (1 + N) * (1 + N) = 1 := by
    rw [add_mul,one_mul,mul_add,mul_one,←sq,hn,add_zero,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
  exact ⟨by omega, (Matrix.rank_of_isUnit _ (IsUnit.of_mul_eq_one _ hi)).trans
    (Fintype.card_fin 4)⟩

theorem signatures : reps.map (fun r => signature (form r)) =
    [(0,4,true),(1,4,false),(2,2,true),(2,3,false),(2,4,true),(2,4,false),
     (3,3,false),(3,4,false),(4,2,true),(4,3,false),(4,4,true),(4,4,false),
     (3,2,false),(4,2,false),(4,0,true),(4,1,false)] := by
  rw [List.map_congr_left (g := profile) (fun _ hr => profile_eq (reps_bounded _ hr))]
  decide +kernel

/-- For a nonzero square-zero operator the distinct choices of Δ are the
transvection, the alternating rank-two case and the nonalternating rank-two case. -/
def canonical (r : ℕ) : List ℕ :=
  if r = 1 then alternating else if r = 6 then missing else twoPairs

theorem canonical_model {r : ℕ} (hr : r ∈ [1,6,7]) :
    Congruent (form r) (part (canonical r)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact model_classes.2.1
  · exact model_classes.2.2.2.2
  · exact model_classes.2.2.2.1

theorem operator_iff (d : List ℕ) (N : Mat) :
    Congruent (part d) (J * N) ↔ ∃ P, Sp P ∧ operator d * P = P * (1 + N) := by
  rw [part,delta_conjugacy,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem operator_classification {N : Mat} (hs : (J * N).IsSymm)
    (hn : N ^ 2 = 0) (hz : N ≠ 0) :
    ∃! d, d ∈ [alternating,missing,twoPairs] ∧
      ∃ P, Sp P ∧ operator d * P = P * (1 + N) := by
  obtain ⟨r,⟨hr,he⟩,hu⟩ := classify_nonzero hs hn hz
  rw [show [alternating,missing,twoPairs] = [1,6,7].map canonical by rfl]
  simp only [← operator_iff]
  refine ⟨canonical r,⟨List.mem_map_of_mem hr,(canonical_model hr).symm.trans he⟩,?_⟩
  rintro d ⟨hd,h⟩
  obtain ⟨s,hsm,rfl⟩ := List.mem_map.mp hd
  exact congrArg canonical (hu s ⟨hsm,(canonical_model hsm).trans h⟩)

theorem Congruent.orbitSize_eq {M L : Mat} (h : Congruent M L) : orbitSize M = orbitSize L := by
  have he : {A : Mat | Congruent M A} = {A : Mat | Congruent L A} := by
    ext A
    exact ⟨fun k => h.symm.trans k,fun k => h.trans k⟩
  rw [orbitSize,orbitSize,he]

/-- Any choice of representatives in the sixteen orbits gives the same tables.
The explicit tables appear in orbit_sizes and all_tallies. -/
theorem uniform_tables (z : 𝕂) (models : ℕ → Mat)
    (h : ∀ r ∈ reps, Congruent (form r) (models r)) :
    reps.map (fun r => orbitSize (models r)) = reps.map (fun r => orbitSize (form r)) ∧
    reps.map (fun r => tally z (models r)) = reps.map (fun r => tally z (form r)) :=
  ⟨List.map_congr_left fun r hr => (h r hr).orbitSize_eq.symm,
    List.map_congr_left fun r hr => ((h r hr).tally_eq z).symm⟩

theorem old_models {ω : 𝕂} (hw : ω^2 = 1 + ω) (models : List ℕ → Mat)
    (h : ∀ d ∈ deltas, Congruent (part d) (models d)) :
    deltas.map (fun d => tally ω (models d)) =
      [(320,320),(320,160),(320,160),(320,160)] := by
  rw [List.map_congr_left (g := fun d => tally ω (part d)) (fun d hd => ((h d hd).tally_eq ω).symm)]
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := model_classes
  simp only [deltas,List.map_cons,List.map_nil,←h₀.tally_eq ω,←h₁.tally_eq ω,←h₂.tally_eq ω,
    ←h₃.tally_eq ω,tally_0 hw,tally_1 hw,tally_7 hw]

theorem missing_orbit {ω : 𝕂} (hw : ω^2 = 1 + ω) {M : Mat}
    (h : Congruent (part missing) M) : tally ω M = (320,192) :=
  ((model_classes.2.2.2.2.trans h).tally_eq ω).symm.trans (tally_6 hw)

theorem diagonal_iff {r : ℕ} {M : Mat} (hr : r ∈ [1,6,7])
    (h : Congruent (form r) M) : (∀ i, M i i = 0) ↔ r = 6 := by
  have hb := reps_bounded _ (nil_mem.mp (List.mem_cons_of_mem _ hr)).1
  have he := congrArg (fun t : ℕ × ℕ × Bool => t.2.2)
    (h.invariant (form_symm _ hb))
  change decide (∀ i, form r i i = 0) = decide (∀ i, M i i = 0) at he
  rw [←decide_eq_true_eq (p := ∀ i, M i i = 0),←he]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide +kernel

/-- Closed count for the entire family of Weil-self-adjoint square-zero
pencils. The diagonal test is on JN. -/
theorem nil_count {ω : 𝕂} (hw : ω^2 = 1 + ω) {N : Mat}
    (hs : (J*N).IsSymm) (hn : N^2 = 0) :
    tally ω (J*N) =
      (320,if N = 0 then 320 else if ∀ i, (J*N) i i = 0 then 192 else 160) := by
  by_cases hz : N = 0
  · rw [ite_eq_left hz,hz,mul_zero,←form_zero]
    exact tally_0 hw
  rw [ite_eq_right hz]
  obtain ⟨r,⟨hr,he⟩,_⟩ := classify_nonzero hs hn hz
  simp only [←he.tally_eq ω,diagonal_iff hr he]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact tally_1 hw
  · exact tally_6 hw
  · exact tally_7 hw


end TwistCompatibility.Genus2.Local.Orbit
