import TwistCompatibility.Genus2.Family.ExtensionCurve
import TwistCompatibility.Genus2.Family.PrimeModels
import TwistCompatibility.Genus2.Family.PencilBlocks

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Triple

open TwistCompatibility.Genus2.Curves.Pullback

theorem supported : Fresh.Supported curve := by unfold Fresh.Supported; decide +kernel

theorem bases (c : Chart) (hc : c ∈ table) : LocalBasis curve c ∧
    SquareClass.readable curve c = true ∧ Hilbert.perpendicular c := by
  have h := List.all_eq_true.mp local_checks.2.2.2.1 c hc
  simp only [Bool.and_eq_true,List.contains_iff_mem] at h
  have hp : c.p = 0 ∨ c.p.Prime :=
    (List.mem_cons.mp h.1).imp_right (supported.2.1 _)
  have hb := AddedPlace.chart_basis supported.1 hp h.2
  simp only [AddedPlace.basisCheck,Bool.and_eq_true] at h
  exact ⟨hb,h.2.1.2,Hilbert.full_perpendicular hb h.2.2⟩

theorem kummer : SquareClass.KummerTable curve table :=
  SquareClass.kummer (fun c h => (bases c h).1) (List.all_eq_true.mpr fun c h => (bases c h).2.1)

theorem graphs :
    Pencil.Ends table 7 baseSeven nil7 ∧ Pencil.Ends table 31 base31 nil31 ∧
    Pencil.Ends table 47 baseFortySeven nilFortySeven := by
  refine ⟨Pencil.checked_ends endpoint_checks.1 Pencil.nilpotents.2.1,
    Pencil.checked_ends endpoint_checks.2.1 Pencil.nilpotents.2.2,
    Pencil.checked_ends endpoint_checks.2.2.1 ?_⟩
  have hz : Pencil.operator nilFortySeven = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hz,sq,zero_mul]

theorem available {p z : ℕ} (hp : p ∈ places curve.old) (hz : z < codes p) :
    rowSpace (2*half p) (localRows table p z) =
      LinearMap.ker (matrix (2*half p) ((localRows table p z).map (dual p))).mulVecLin := by
  have h := local_checks.2.2.1
  simp only [cover,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  let v := table.filter fun t => t.p == p
  have hs : v.map (fun t => scalar p t.d) = List.range (codes p) := h.2 p hp
  have hl : v.length = codes p := by simpa using congrArg List.length hs
  have hlt : z < v.length := hl.symm ▸ hz
  obtain ⟨hc, hp'⟩ := List.mem_filter.mp (List.getElem_mem hlt)
  have he : localRows table p z = v[z].rows := by
    change ((v.map Chart.rows)[z]?).getD [] = _
    simp [hlt]
  rw [he,←beq_iff_eq.mp hp']
  exact (bases _ hc).1.2.2.2.2

theorem equations (key : ℕ → ℕ) (hk : ∀ p ∈ places curve.old, key p < codes p) :
    QuotientKernel curve.old table key (rows curve.old table key) := by
  have hh := local_checks.2.2.2.2
  simp only [complete,Bool.and_eq_true] at hh
  exact AddedPlace.assemble hh.1.1 (fun p => localRows table p (key p))
    (fun _ hp => available hp (hk _ hp))

theorem exact_model : ExactModel curve table := by
  have hh := local_checks.2.2.2.2
  simp only [complete,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hh
  refine ⟨fun z => equations (binaryKey curve.active z) (fun p _ => key_bound _ z p),?_⟩
  intro t ht
  apply equations
  intro p hp
  have hw := hh.2 p hp t.natAbs ht
  rcases Int.natAbs_eq_iff.mp (show t.natAbs = t.natAbs from rfl) with he|he
  · exact (congrArg (scalar p) he).trans_lt hw.1
  · exact (congrArg (scalar p) he).trans_lt hw.2

open AddedPlace in
theorem two_new :
    Presentation curve table (5*17) ∧ dimension curve table (5*17) = 4 := by
  have he : extra curve (5*17) = [5,17] := by decide +kernel
  have hc := two_check
  simp only [rankCheck, Bool.and_eq_true, beq_iff_eq, bounded_spec] at hc
  constructor
  · have hh := hc.1.1.1
    rw [←he] at hh
    simp only [inputCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨hs,ho⟩,hn⟩ := hh
    let s := extra curve (5*17)
    let ps := curve.old ++ s
    have hp (p : ℕ) (h : p ∈ s) : p.Prime :=
      Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1
    refine ⟨fun p h => ramified supported.1 (hp p h) (hn p h),?_⟩
    have ht : prepared { curve with old := ps } ps = true := by
      simp only [prepared, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq]
      exact fun p h => ⟨h,hs p h⟩
    apply assemble ht (localBasisAt curve table (5*17))
    intro p h
    by_cases hm : p ∈ places curve.old
    · rw [localBasisAt,ite_eq_left hm]
      exact available hm (ho p hm)
    · rw [localBasisAt,ite_eq_right hm]
      have hn' : p ∈ s := by
        change p ∈ places curve.old ++ s at h
        exact (List.mem_append.mp h).resolve_left hm
      exact (root_basis supported.1 (hp p hn') (hn p hn')).2.2.2.2
  · rw [dimension,he,nullity,←nullity_eq _ _ hc.1.2]
    omega

end TwistCompatibility.Genus2.Curves.CurveF.Triple
