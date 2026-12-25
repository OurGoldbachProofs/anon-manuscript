import ExactBezout.Torus
import ExactBezout.Fourier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Universal.Spec
open Finset Universal.Frequency
open scoped Classical
variable {G S : Type} [CommGroup G] [Fintype G] [Fintype S]

def label (x : S → G) (T : G →* G) (i : S) : G ⧸ T.range := QuotientGroup.mk' _ (x i)

variable [DecidableEq G]

def index (T : G →* G) := Fintype.card (G ⧸ T.range)

theorem kernelIndex (T : G →* G) : index T = Nat.card T.ker := by
  have e := Subgroup.card_eq_card_quotient_mul_card_subgroup T.range
  rw [Nat.card_eq_fintype_card (α := G ⧸ T.range)] at e
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (e.symm.trans (Subgroup.card_ker_mul_card_range T).symm)

theorem indexPos (T : G →* G) : 0 < index T := Fintype.card_pos

/-- The left fibre product over a translate has exactly k points per occupied label entry. -/
theorem hitsIdentity (x : S → G) (T : G →* G) (z : G) :
    hits x T z = index T * load (label x T) (QuotientGroup.mk' _ z) := by
  let C := {i // label x T i = QuotientGroup.mk' T.range z}
  have rep (i : C) : ∃ y, T y = z⁻¹ * x i.val :=
    QuotientGroup.eq.mp i.property.symm
  choose r hr using rep
  let L := {a : G × S // x a.2 = z * T a.1}
  let pos (u : L) : C := ⟨u.val.2, by
    symm
    apply QuotientGroup.eq.mpr
    exact ⟨u.val.1, by rw [u.property, inv_mul_cancel_left]⟩⟩
  have eq (i : C) : x i.val = z * T (r i) := by rw [hr, mul_inv_cancel_left]
  have rel (u : L) : T u.val.1 = T (r (pos u)) := by
    rw [hr]
    change _ = z⁻¹ * x u.val.2
    rw [u.property, inv_mul_cancel_left]
  let e : L ≃ T.ker × C := {
    toFun := fun u => (⟨u.val.1 / r (pos u), by
      change T _ = 1
      rw [map_div, rel u, div_self']⟩, pos u)
    invFun := fun v => ⟨(v.1.val * r v.2, v.2.val), by
      change x v.2.val = z * T (v.1.val * _)
      rw [map_mul, show T v.1.val = 1 from v.1.property, one_mul, eq]⟩
    left_inv := fun u => Subtype.ext (Prod.ext (div_mul_cancel _ _) rfl)
    right_inv := fun v => Prod.ext (Subtype.ext (mul_div_cancel_right _ _)) rfl }
  rw [kernelIndex, Nat.card_eq_fintype_card]
  refine ((Fintype.card_congr e).trans (Fintype.card_prod T.ker C)).trans ?_
  unfold load
  simp only [← Nat.card_eq_fintype_card]
  rfl

theorem cosetCap (x : S → G) (T : G →* G) (D : ℕ) (h : ∀ z, hits x T z ≤ D)
    (c : G ⧸ T.range) : load (label x T) c ≤ D / index T := by
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective T.range c
  rw [Nat.le_div_iff_mul_le (indexPos T), mul_comm, ← hitsIdentity]
  exact h z

structure Spectrum (x : S → G) (T : G →* G) (b : ℕ) : Prop where
  cap : ∀ c, load (label x T) c ≤ b
  bound : Fintype.card S ≤ index T * b
  exactSum : ∑ c, (b - load (label x T) c) = index T * b - Fintype.card S
  equiv : Fintype.card S = index T * b ↔ ∀ c, load (label x T) c = b
  linfty : ∀ χ : Dual (G ⧸ T.range), χ ≠ 0 →
    ‖wave (label x T) χ‖ ≤ ((index T * b - Fintype.card S : ℕ) : ℝ)
  ltwo : ∑ χ ∈ (univ : Finset (Dual (G ⧸ T.range))).erase 0, ‖wave (label x T) χ‖ ^ 2 ≤
    (Fintype.card S : ℝ) * ↑(index T * b - Fintype.card S : ℕ)
  pairs : ∑ c, load (label x T) c ^ 2 ≤ Fintype.card S * b

theorem assembleSpectrum (x : S → G) (T : G →* G) (D : ℕ) (h : ∀ z, hits x T z ≤ D) :
    Spectrum x T (D / index T) := by
  have u := cosetCap x T D h
  exact ⟨u, capacity _ _ u, exactDeficit _ _ u, saturated _ _ u, peak _ _ u,
    energy _ _ u, collision _ _ u⟩

def powerHom {K ι : Type} [Field K] [Fintype ι] (U : ι → ι → ℕ) :
    (ι → Kˣ) →* (ι → Kˣ) where
  toFun := pullPower U
  map_one' := by ext j; simp [pullPower]
  map_mul' := by
    intro a b
    funext j
    simp [pullPower, mul_pow, prod_mul_distrib]

theorem modularSpectrum {K ι : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (x : S → ι → Kˣ) (U : ι → ι → ℕ) {D : ℕ}
    (h : TranslateBounds x (pullPower U) D) :
    Spectrum x (powerHom U) (D / index (powerHom (K := K) U)) :=
  assembleSpectrum x (powerHom U) D h.cap

end Universal.Spec
