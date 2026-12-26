import CondensedCrown.EndSelectors
import CondensedCrown.EndOffDiagonal
import CondensedCrown.EndScalars

/-! The center of the endomorphism ring of the actual quotient object. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


lemma tail_step (hp : 2 ≤ p) {f : matrices p}
    (hf : operate p f ∈ Subring.center (End (corona p))) (n : ℕ) :
    ∃ N, ∀ i ≥ N, digit p n (cell (raw f) (i+1) (i+1)) = digit p n (cell (raw f) i i) := by
  obtain ⟨N,hN⟩ := central_agree hp hf (rightShift hp) n
  refine ⟨N,fun i hi => ?_⟩
  have e := hN (i+1) (by omega) i
  have he : cell (raw (rightShift hp * f)) (i+1) i = cell (raw f) i i := by
    apply End.ext
    change single _ i ≫ (raw f ≫ raw (rightShift hp)) ≫ coord _ _ = _
    rw [Category.assoc,right_shift_eq,shift_succ]
    rfl
  rw [he,rightShift,put_cell] at e
  exact e.symm

lemma diagonal_limit (hp : 2 ≤ p) {f : matrices p}
    (hf : operate p f ∈ Subring.center (End (corona p))) :
    ∃ x : Scalar p, ∀ n, ∃ N, ∀ i ≥ N, digit p n (cell (raw f) i i) = digit p n x := by
  choose t ht using tail_step hp hf
  let y (n : ℕ) := digit p n (cell (raw f) (t n) (t n))
  have hy (n i : ℕ) (hi : t n ≤ i) : digit p n (cell (raw f) i i) = y n := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (ht n i hi).trans ih
  have hc (n : ℕ) : transition (fixedBase p) n (y (n+1)) = y n := by
    let i := max (t (n+1)) (t n)
    rw [← hy (n+1) i (le_max_left _ _),← hy n i (le_max_right _ _),digit_spec,digit_spec]
    exact residues_compatible _ _ _
  obtain ⟨x,hx⟩ := compatible_scalar hp y hc
  exact ⟨x,fun n => ⟨t n,fun i hi => (hy n i hi).trans (hx n).symm⟩⟩

theorem central_scalar (hp : 2 ≤ p) (g : End (corona p))
    (hg : g ∈ Subring.center (End (corona p))) : ∃ x, scalarAction hp x = g := by
  obtain ⟨f,rfl⟩ := operate_surjective hp g
  obtain ⟨x,hx⟩ := diagonal_limit hp hg
  refine ⟨x,Eq.symm ((agree hp f (diag hp (fun _ => x))).mpr ?_)⟩
  intro n
  obtain ⟨N,hN⟩ := hx n
  obtain ⟨M,hM⟩ := off_diagonal hp hg n
  refine ⟨max M N,fun i hi j => ?_⟩
  change digit p n _ = digit p n (cell (diagonalOp (fun _ => x)) i j)
  rw [diag_cell]
  split
  · subst j
    exact hN i (by omega)
  rw [map_zero]
  exact hM i (by omega) j (by assumption)

def toCenter (hp : 2 ≤ p) : Scalar p →+* Subring.center (End (corona p)) :=
  (scalarAction hp).codRestrict _ (scalar_central hp)

def centerScalars (hp : 2 ≤ p) : Scalar p ≃+* Subring.center (End (corona p)) :=
  RingEquiv.ofBijective (toCenter hp)
    ⟨fun _ _ h => scalar_faithful hp (congrArg Subtype.val h),fun g => by
      obtain ⟨x,hx⟩ := central_scalar hp g.val g.property
      exact ⟨x,Subtype.ext hx⟩⟩

def center (p : ℕ) [Fact p.Prime] : Subring.center (End (corona p)) ≃+* ℤ_[p] :=
  (centerScalars (Fact.out : p.Prime).two_le).symm.trans (scalars p)

end CondensedCrown.Corona
