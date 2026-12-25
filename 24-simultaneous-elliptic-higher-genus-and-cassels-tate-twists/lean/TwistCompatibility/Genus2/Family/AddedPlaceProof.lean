import TwistCompatibility.Genus2.Family.AddedPlace
import TwistCompatibility.Genus2.Family.Kummer
import TwistCompatibility.Genus2.Family.Equation
import TwistCompatibility.Genus2.Family.HilbertForm

noncomputable section
namespace TwistCompatibility.Genus2.Curves.AddedPlace

open TwistCompatibility.Genus2.Curves.Pullback Module

local notation "𝔹" => ZMod 2

theorem chart_basis {E : Curve} (h5 : E.roots.length = 5) {c : Chart}
    (hp : c.p = 0 ∨ c.p.Prime) (hc : basisCheck E c = true) : LocalBasis E c := by
  simp only [basisCheck,Bool.and_eq_true,bounded_spec,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hv,hb⟩,hm⟩,hr⟩,hp'⟩,_⟩,_⟩ := hc
  simp only [Chart.valid,lagrangian,Bool.and_eq_true,beq_iff_eq] at hv
  simp only [List.all_eq_true,Bool.not_eq_true'] at hp'
  have hs : finrank 𝔹 (rowSpace (2*half c.p) c.rows) = half c.p :=
    (rank_span _ _ (fun x hx => hb x (List.mem_append_right _ hx))).symm.trans hv.1.1.2.1.2
  have he (w : Point) (hw : w ∈ c.pts) : pointOK E c.p c.d w = true := by
    have h := List.all_eq_true.mp hv.1.2 w hw
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  refine ⟨?_,hv.1.1.2.1.1,hs,same_rows hb hv.1.1.2.1.2 hv.2.1.2 hv.2.2,?_⟩
  · rcases hp with hp|hp
    · refine .inl ⟨hp,fun w hw => ?_⟩
      have hz := he w hw
      simp [pointOK,hp] at hz
      exact cleared h5 hz.1 ⟨0,by simp [hz.2]⟩
    · refine .inr ⟨hp,?_⟩
      let : Fact c.p.Prime := ⟨hp⟩
      intro w hw
      obtain ⟨hden,hy⟩ := affine_square (he w hw)
      exact cleared h5 hden hy
  · apply Submodule.eq_of_le_of_finrank_eq (dot_ker hp')
    rw [hs,←nullity_eq _ _ hm,hr]
    omega

theorem root_basis {E : Curve} (h5 : E.roots.length = 5) {p : ℕ} (hp : p.Prime)
    {d : ℤ} (hc : rootCheck E d p = true) :
    LocalBasis E (roots E d p) :=
  chart_basis h5 (.inr hp) (Bool.and_eq_true_iff.mp hc).1

theorem ramified {E : Curve} (h5 : E.roots.length = 5) {p : ℕ} (hp : p.Prime)
    {d : ℤ} (hc : rootCheck E d p = true) :
    SquareClass.KummerTable E [roots E d p] ∧ Hilbert.perpendicular (roots E d p) ∧
    Function.Bijective (matrix 4 ((roots E d p).rows.map (· >>> 4))).mulVecLin := by
  have hb := root_basis h5 hp hc
  simp only [rootCheck,basisCheck,Bool.and_eq_true] at hc
  refine ⟨SquareClass.kummer ?_ ?_, Hilbert.full_perpendicular hb hc.1.2,
    CurveH.valuation_bijective hc.2⟩
  · simpa using hb
  · simpa using hc.1.1.2

def extra (E : Curve) (d : ℤ) : List ℕ :=
  d.natAbs.primeFactorsList.filter fun p => p ∉ 2 :: E.old

def dimension (E : Curve) (l : List Chart) (d : ℤ) : ℕ :=
  nullity (4*((E.old ++ extra E d).length + 2)) (equations E l d (extra E d))

/-- The old and new generators are all retained, with four columns each. -/
def Presentation (E : Curve) (l : List Chart) (d : ℤ) : Prop :=
  let ps := E.old ++ extra E d
  (∀ p ∈ extra E d, SquareClass.KummerTable E [roots E d p] ∧
    Hilbert.perpendicular (roots E d p) ∧
    Function.Bijective (matrix 4 ((roots E d p).rows.map (· >>> 4))).mulVecLin) ∧
  ∀ x : Word, cut (4*(ps.length+2)) x ∈
    LinearMap.ker (matrix _ (equations E l d (extra E d))).mulVecLin ↔
    ∀ p ∈ places ps, cut (2*half p) (localVector p (sources ps) x) ∈
      rowSpace _ (localBasisAt E l d p)

/-- Pull back a family of self-dual row spaces. The number of places is arbitrary. -/
theorem assemble {E : Curve} {ps : List ℕ} (hh : prepared E ps = true)
    (f : ℕ → List ℕ)
    (hf : ∀ p ∈ places ps, rowSpace (2*half p) (f p) =
      LinearMap.ker (matrix (2*half p) ((f p).map (dual p))).mulVecLin)
    (x : Word) : cut (4*(ps.length+2)) x ∈
      LinearMap.ker (matrix _ ((places ps).flatMap fun p => (f p).map (project ps p))).mulVecLin ↔
    ∀ p ∈ places ps, cut (2*half p) (localVector p (sources ps) x) ∈ rowSpace _ (f p) := by
  have he (p : ℕ) (h : p ∈ places ps) :
      cut (2*half p) (localVector p (sources ps) x) ∈ rowSpace _ (f p) ↔
      ∀ r ∈ f p, pairing (4*(ps.length+2)) (project ps p r) x = 0 := by
    rw [hf p h,kernel_iff]
    simp [projected hh h]
  rw [kernel_iff]
  constructor
  · intro hx p h
    exact (he p h).mpr fun _ hr => hx _ (List.mem_flatMap.mpr ⟨p,h,List.mem_map_of_mem hr⟩)
  · intro hx r hr
    obtain ⟨p,h,hp'⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,h',rfl⟩ := List.mem_map.mp hp'
    exact (he p h).mp (hx p h) s h'

theorem full {E : Curve} {l : List Chart} (ht : cover E l = true)
    (hv : validated E l = true) (d : ℤ)
    (hc : inputCheck E d (extra E d) = true) :
    Presentation E l d := by
  have h5 : E.roots.length = 5 := by
    simp only [validated,Bool.and_eq_true,beq_iff_eq] at hv
    exact hv.1.1.1.1
  simp only [inputCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hs,ho⟩,hn⟩ := hc
  have hp (p : ℕ) (h : p ∈ extra E d) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1
  refine ⟨fun p h => ramified h5 (hp p h) (hn p h),?_⟩
  let ps := E.old ++ extra E d
  have hh : prepared { E with old := ps } ps = true := by
    simp only [prepared, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      decide_eq_true_eq]
    exact fun p h => ⟨h,hs p h⟩
  apply assemble hh (localBasisAt E l d)
  intro p h
  generalize hloc : localBasisAt E l d p = b
  unfold localBasisAt at hloc
  split at hloc <;> subst b
  · rename_i hm
    obtain ⟨c,_,rfl,_,hr,hb⟩ := entry ht hv p hm _ (ho p hm)
    rw [hr]
    exact hb.2.2.2.2
  · rename_i hm
    have hn' : p ∈ extra E d := by
      have he : places ps = places E.old ++ extra E d := by rfl
      rw [he] at h
      exact (List.mem_append.mp h).resolve_left hm
    exact (root_basis h5 (hp p hn') (hn p hn')).2.2.2.2

theorem result {E : Curve} {l : List Chart} (ht : cover E l = true)
    (hv : validated E l = true) {d : ℤ} {s : List ℕ} {k : ℕ}
    (hs : extra E d = s) (hc : rankCheck E l d s k = true) :
    Presentation E l d ∧ dimension E l d = 4 + k := by
  subst s
  simp only [rankCheck, Bool.and_eq_true, beq_iff_eq, bounded_spec] at hc
  refine ⟨full ht hv d hc.1.1.1,?_⟩
  rw [dimension,nullity,←nullity_eq _ _ hc.1.2]
  omega

theorem D : Presentation CurveD.model CurveD.charts (5*7) ∧
    dimension CurveD.model CurveD.charts (5*7) = 4 :=
  result CurveD.charts_valid CurveD.verified (by decide +kernel) D35

theorem F : Presentation CurveF.model CurveF.charts (5*23) ∧
    dimension CurveF.model CurveF.charts (5*23) = 4 :=
  result CurveF.charts_valid CurveF.verified (by decide +kernel) F115

theorem G_even : Presentation CurveG.model CurveG.charts (5*79) ∧
    dimension CurveG.model CurveG.charts (5*79) = 4 :=
  result CurveG.charts_valid CurveG.verified (by decide +kernel) G395

theorem G_odd : Presentation CurveG.model CurveG.charts (5*13) ∧
    dimension CurveG.model CurveG.charts (5*13) = 5 :=
  result CurveG.charts_valid CurveG.verified (by decide +kernel) G65

theorem H : Presentation CurveH.model CurveH.charts (2*3) ∧
    dimension CurveH.model CurveH.charts (2*3) = 5 :=
  result CurveH.charts_valid CurveH.verified (by decide +kernel) H6

end TwistCompatibility.Genus2.Curves.AddedPlace
