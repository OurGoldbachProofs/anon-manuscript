import TwistCompatibility.Genus2.Family.DecoupledData
import TwistCompatibility.Genus2.Family.AddedPlaceProof
import TwistCompatibility.Genus2.Family.PencilBlocks

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Decoupled

theorem prime : Nat.Prime 193 := by decide +kernel

theorem lift_square {p : ℕ} [Fact p.Prime] {a : ℤ} (u k : ℤ)
    (hc : (2*u) % p ≠ 0) (he : a = u^2 + (p:ℤ)*k) :
    IsSquare (a : ℚ_[p]) := by
  obtain ⟨z,hz⟩ := correction (p := p) (2*u) k hc
  refine ⟨(u:ℚ_[p])+z,?_⟩
  rw [he]
  push_cast at hz ⊢
  linear_combination -hz

/-- The old global generators are local squares at the added place. -/
theorem incoming :
    letI : Fact (Nat.Prime 193) := ⟨prime⟩
    ∀ a ∈ Pullback.sources model.old, IsSquare (a : ℚ_[193]) := by
  let : Fact (Nat.Prime 193) := ⟨prime⟩
  intro a ha
  change a ∈ [-1,2,3,7,31] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact lift_square 81 (-34) (by decide) (by decide)
  · exact lift_square 52 (-14) (by decide) (by decide)
  · exact lift_square 14 (-1) (by decide) (by decide)
  · exact lift_square 59 (-18) (by decide) (by decide)
  · exact lift_square 80 (-33) (by decide) (by decide)

/-- The new column vanishes in every old local square-class space. -/
theorem outgoing {p : ℕ} [Fact p.Prime] (hp : p ∈ 2 :: model.old) :
    IsSquare ((193 : ℤ) : ℚ_[p]) := by
  change p ∈ [2,3,7,31] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · obtain ⟨z,hz⟩ := correction (p := 2) 1 24 (by decide)
    refine ⟨1+2*z,?_⟩
    push_cast at hz ⊢
    linear_combination -4*hz
  · exact lift_square 1 64 (by decide) (by decide)
  · exact lift_square 2 27 (by decide) (by decide)
  · exact lift_square 10 3 (by decide) (by decide)

theorem place_prime {p : ℕ} (hp : p ∈ Pullback.places extended.old) :
    p = 0 ∨ p.Prime := by
  change p ∈ [0,2,3,7,31,193] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem bases (c : Chart) (hc : c ∈ table) : LocalBasis extended c ∧
    SquareClass.readable extended c = true ∧ Hilbert.perpendicular c := by
  have h := List.all_eq_true.mp table_check.2.1 c hc
  simp only [Bool.and_eq_true,List.contains_iff_mem] at h
  have hb := AddedPlace.chart_basis (by rfl : extended.roots.length = 5) (place_prime h.1) h.2
  simp only [AddedPlace.basisCheck,Bool.and_eq_true] at h
  exact ⟨hb,h.2.1.2,Hilbert.full_perpendicular hb h.2.2⟩

theorem kummer : SquareClass.KummerTable extended table :=
  SquareClass.kummer (fun c h => (bases c h).1) (List.all_eq_true.mpr fun c h => (bases c h).2.1)

theorem graphs : Pencil.Ends table 193 [0,0,0,0] [0,0,0,0] := by
  apply Pencil.checked_ends graph_check
  have hz : Pencil.operator [0,0,0,0] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hz, sq, zero_mul]


open TwistCompatibility.Genus2.Curves.Pullback

set_option maxRecDepth 4096 in
theorem available :
    ∀ p ∈ places extended.old, ∀ z ∈ List.range (codes p),
      ∃ c ∈ table, c.p = p ∧ scalar p c.d = z ∧ localRows table p z = c.rows := by
  decide +kernel

theorem equations (key : ℕ → ℕ) (hk : ∀ p ∈ places extended.old, key p < codes p) :
    QuotientKernel extended.old table key (rows extended.old table key) := by
  have hh := table_check.2.2
  simp only [complete,Bool.and_eq_true] at hh
  apply AddedPlace.assemble hh.1.1 (fun p => localRows table p (key p))
  intro p hp
  obtain ⟨c,hc,rfl,_,he⟩ := available p hp _ (List.mem_range.mpr (hk p hp))
  rw [he]
  exact (bases c hc).1.2.2.2.2

theorem exact_model : ExactModel extended table := by
  have hh := table_check.2.2
  simp only [complete,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hh
  refine ⟨fun z => equations (binaryKey extended.active z) (fun p _ => key_bound _ z p),?_⟩
  intro t ht
  apply equations
  intro p hp
  have hw := hh.2 p hp t.natAbs ht
  rcases Int.natAbs_eq_iff.mp (show t.natAbs = t.natAbs from rfl) with he|he
  · exact (congrArg (scalar p) he).trans_lt hw.1
  · exact (congrArg (scalar p) he).trans_lt hw.2

end TwistCompatibility.Genus2.Curves.CurveF.Decoupled
