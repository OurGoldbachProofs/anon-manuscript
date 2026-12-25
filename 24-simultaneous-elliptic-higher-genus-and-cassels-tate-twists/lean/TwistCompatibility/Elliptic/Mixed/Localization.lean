import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed

open Module LinearMap Submodule

abbrev F := ZMod 2

/-- The old rational part, regarded as a subspace of the old candidates. -/
def rationalPart {U R : Type} [AddCommGroup U] [Module F U] [AddCommGroup R] [Module F R]
    (B : Submodule F U) (ι : R →ₗ[F] U) : Submodule F B :=
  (range ι).comap B.subtype

theorem rationalPart_eq {U R : Type} [AddCommGroup U] [Module F U]
    [AddCommGroup R] [Module F R] (B : Submodule F U) (ι : R →ₗ[F] U) :
    (rationalPart B ι).map B.subtype = B ⊓ range ι := by
  rw [rationalPart, map_comap_subtype]

variable {U P : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- The two complementary local spaces are identified with the same
coordinate space P using their perfect cross-pairing. -/
structure Localization (B S : Submodule F U) (P : Type) [AddCommGroup P] [Module F P]
    (split : Bool) where
  unit : U →ₗ[F] P
  twist : U →ₗ[F] P
  pairing : LinearMap.BilinForm F P
  perfect : pairing.Nondegenerate
  localSize : finrank F P = 1 + split.toNat
  reciprocity : ∀ u ∈ B, ∀ v ∈ S, pairing (unit u) (twist v) = 0
  sameKernel : B ⊓ ker unit = S ⊓ ker twist
  torsion : ∃ v ∈ S, twist v ≠ 0

variable {B S : Submodule F U} {split : Bool} (L : Localization B S P split)

def ell := finrank F (B.map L.unit)
def excess := finrank F (S.map L.twist) - 1
def s (S : Submodule F U) := finrank F S - 1

omit [FiniteDimensional F P] in
theorem torsion_positive : 0 < finrank F (S.map L.twist) := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨v,hv,ht⟩ := L.torsion
  have hm : L.twist v ∈ S.map L.twist := ⟨v,hv,rfl⟩
  rw [Submodule.finrank_eq_zero.mp h, mem_bot] at hm
  exact ht hm

theorem local_bound : ell L + excess L ≤ split.toNat := by
  have inc : S.map L.twist ≤ L.pairing.orthogonal (B.map L.unit) := by
    rintro _ ⟨y,hy,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact L.reciprocity x hx y hy
  have a := Genus2.dimensionPerp L.perfect (B.map L.unit)
  rw [L.localSize] at a
  have b := Submodule.finrank_mono inc
  have c := torsion_positive L
  unfold ell excess
  omega

theorem dimension : s S = finrank F B - ell L + excess L ∧
    ell L ≤ finrank F B ∧ ell L ≤ split.toNat ∧ excess L ≤ split.toNat - ell L := by
  have h := Genus2.restrictedRank L.unit B
  have k := Genus2.restrictedRank L.twist S
  rw [L.sameKernel] at h
  have p := torsion_positive L
  have q := local_bound L
  unfold ell excess at *
  unfold s
  omega

theorem inert (hi : split = false) : ell L = 0 ∧ excess L = 0 ∧ s S = finrank F B := by
  have a := local_bound L
  subst split
  rw [Bool.toNat_false] at a
  have b := (dimension L).1
  omega

include L in
theorem obstruction : finrank F B ≤ s S + 1 := by
  have a := dimension L
  cases split <;> simp only [Bool.toNat_false,Bool.toNat_true] at * <;> omega

theorem parity_unique {b l e e' : ℕ} (he : l + e ≤ split.toNat) (he' : l + e' ≤ split.toNat)
    (h : (b - l + e) % 2 = (b - l + e') % 2) : e = e' := by
  cases split <;> simp only [Bool.toNat_false,Bool.toNat_true] at * <;> omega

/-- Parity w and target r are encoded by 0 and 1. -/
theorem success_iff {r w : ℕ} (hr : r ≤ 1) (hw : s S % 2 = w) :
    s S = r ↔ w = r ∧ finrank F B ≤ r + ell L := by
  have a := dimension L
  have b := local_bound L
  cases split <;> simp only [Bool.toNat_false,Bool.toNat_true] at * <;> omega

end TwistCompatibility.Elliptic.Mixed
