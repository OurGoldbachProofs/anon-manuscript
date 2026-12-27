module
public import QuarticAndSexticTwistsMordell.QstWindow
public import QuarticAndSexticTwistsMordell.QstKummer
public import QuarticAndSexticTwistsMordell.QstWitnesses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- Coordinates in the order -1, 2, 17. The first row tests the real
place and the last three test the local basis 2, 3, 5 at the dyadic place.
At 17 the three generators all have square unit part. -/
abbrev SquareBits := ZMod 2 × ZMod 2 × ZMod 2

def localizationTwo (x : SquareBits) : SquareBits := (x.2.1,x.1,x.1)

def imageTwo (b : ℤ) (u : SquareBits) : Bool :=
  if b = -68 then true else
  if b = -544 then u.2.1 == u.2.2 else
  if b = 17 then u == 0 else u.2 == 0

def descentRows (b : ℤ) (x : SquareBits) : ZMod 2 × ZMod 2 :=
  (if b > 0 then x.1 else 0, if b = 17 then x.2.1 else 0)

def localLabels (b : ℤ) : Finset SquareBits :=
  Finset.univ.filter (fun x => descentRows b x = 0)

theorem local_matrix_check :
    ∀ b ∈ ([-68,17,-544,136] : List ℤ), ∀ x : SquareBits,
    descentRows b x = 0 ↔ (0 < b → x.1 = 0) ∧ imageTwo b (localizationTwo x) = true := by
  decide +kernel

theorem local_cassels_check :
    (localLabels (-68)).card = 8 ∧ (localLabels 17).card = 2 ∧
    (localLabels (-544)).card = 8 ∧ (localLabels 136).card = 4 ∧
    (localLabels (-68)).card * 2^3 = (localLabels 17).card * (2*8*2) ∧
    (localLabels (-544)).card * 2^3 = (localLabels 136).card * (2*4*2) := by
  decide +kernel

variable {G : Type} [AddCommGroup G] {r : ℕ}

/-- The comparison includes the full two-Selmer dimension and a pairing
minor. Individual isogeny Selmer dimensions alone do not supply them. -/
theorem case_neg17 (C : Comparison 2 r 1 3 1 G) :
    r = 0 ∧ Nonempty (G ≃+ (Fin 2 → ZMod 2)) :=
  lift_two C (Nat.zero_le _) (by decide)

theorem case_neg136 (C : Comparison 2 r 1 4 1 G) (L : Lattice (qCurve (-136)).Point r) :
    r = 1 ∧ Nonempty (G ≃+ (Fin 2 → ZMod 2)) := by
  apply lift_two C _ (by decide)
  obtain ⟨h,hP⟩ := quartic136_point
  by_contra! he
  have hr : r = 0 := by omega
  subst r
  exact hP ((L.kernel _).mp (Subsingleton.elim _ _))

theorem case_positive_density (s : ℕ → Finset ℤ) (rank : ℤ → ℕ)
    (hf : ∀ B, ∀ d ∈ s B, PowerFree 4 d)
    (H : ∀ d, PowerFree 4 d → StrongBSD (qCurve d).Point (quarticSign d) (rank d))
    (stats : SignStatistics s quarticSign (1/2)) :
    Filter.Tendsto (fun B => (((s B).filter fun d => Odd (rank d)).card : ℝ) /
      ((s B).card : ℝ)) Filter.atTop (nhds (1/2)) :=
  quartic_density s rank hf H _ stats

theorem narrow_residue_wall :
    quarticTwo 1 1 = 1 ∧ quarticTwo 3 1 = -1 ∧
    quarticSign 2 = -1 ∧ quarticSign 8 = 1 ∧
    quarticSign (-5) = -1 ∧ quarticSign 3 = 1 := by decide +kernel

end QuarticAndSexticTwistsMordell
