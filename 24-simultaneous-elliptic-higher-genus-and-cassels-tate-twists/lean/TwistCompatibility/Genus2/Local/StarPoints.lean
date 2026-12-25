import TwistCompatibility.Genus2.Local.StarRootChart

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Family
local notation "𝔹" => ZMod 2

/-- Extension data needed to read the factors of a closed point. -/
structure Place {K : Type} [Field K] (s : Symbols K) where
  E : Type
  [field : Field E]
  g : K →+* E
  sym : Symbols E
  e : ℕ
  f : ℕ
  pos_e : 0 < e
  pos_f : 0 < f
  w : 𝔹
  ord_map : ∀ x, x ≠ 0 → sym.ord (g x) = (e : ℤ) * s.ord x
  unit_map : ∀ x, x ≠ 0 → s.ord x = 0 → sym.sign (g x) = (f : 𝔹) * s.sign x

attribute [instance] Place.field

namespace Place

variable {K : Type} [Field K] {s : Symbols K} (F : Place s) (C : RootChart s)

def factors (x : F.E) : Fin 6 → F.E :=
  fun k => if C.pole = true ∧ k = 5 then 1 else x - F.g (C.r k)

theorem difference (x : F.E) {k j : Fin 6} (hk : C.leaf k) (hj : C.leaf j) :
    F.factors C x k - F.factors C x j = F.g (C.r j - C.r k) := by
  have hk' : ¬(C.pole = true ∧ k = 5) := fun h => hk h.1 h.2
  have hj' : ¬(C.pole = true ∧ j = 5) := fun h => hj h.1 h.2
  simp only [factors,ite_eq_right hk',ite_eq_right hj',map_sub]
  abel

theorem nonzero_difference (x : F.E) {k j : Fin 6} (hk : C.leaf k) (hj : C.leaf j)
    (he : k ≠ j) : F.factors C x k ≠ F.factors C x j := by
  apply sub_ne_zero.mp
  rw [F.difference C x hk hj]
  exact fun h => Ne.symm (C.distinct _ _ hk hj he)
    (sub_eq_zero.mp (F.g.injective (h.trans (map_zero F.g).symm)))

theorem ord_difference (x : F.E) {k j : Fin 6} (hk : C.leaf k) (hj : C.leaf j)
    (he : k ≠ j) : F.sym.ord (F.factors C x k - F.factors C x j) =
      if pairIndex k ∈ C.I ∧ pairIndex k = pairIndex j then (F.e : ℤ) * C.n (pairIndex k) else 0 := by
  rw [F.difference C x hk hj,F.ord_map _ (sub_ne_zero.mpr (Ne.symm (C.distinct _ _ hk hj he))),
    C.depth _ _ hk hj he]
  split <;> simp

theorem sign_difference (x : F.E) {k j : Fin 6} (hk : C.leaf k) (hj : C.leaf j)
    (he : pairIndex k ≠ pairIndex j) : F.sym.sign (F.factors C x k - F.factors C x j) =
      (F.f : 𝔹) * C.units k j := by
  have hn : k ≠ j := fun h => he (congrArg pairIndex h)
  have hv := C.depth _ _ hk hj hn
  rw [ite_eq_right (fun h => he h.2)] at hv
  rw [F.difference C x hk hj,
    F.unit_map _ (sub_ne_zero.mpr (Ne.symm (C.distinct _ _ hk hj hn))) hv,C.at_finite hk hj]

end Place

/-- Ordinary affine points, allowing a different residue field for each point.
The normalization at unit coefficient valuation removes the square factor. -/
structure Closed {K : Type} [Field K] {s : Symbols K} (C : RootChart s) (D : K) where
  F : Place s
  x : F.E
  y : F.E
  away : ∀ k, F.factors C x k ≠ 0
  equation : y^2 = F.g D * ∏ k, F.factors C x k

namespace Closed

variable {K : Type} [Field K] {s : Symbols K} {C : RootChart s} {D : K}
    (P : Closed C D)

def affine (hd : D ≠ 0) (hu : s.ord D = 0) :
    Affine P.F.sym C.I C.n C.units (s.sign D) where
  e := P.F.e
  f := P.F.f
  pos_e := P.F.pos_e
  pos_f := P.F.pos_f
  w := P.F.w
  pole := C.pole
  single := C.single
  z := P.F.factors C P.x
  pole_factor := by intro hp; simp [Place.factors,hp]
  pole_sign := C.quintic_units
  distinct := fun _ _ => P.F.nonzero_difference C P.x
  differences := fun _ _ => P.F.ord_difference C P.x
  distinct_sign := fun _ _ => P.F.sign_difference C P.x
  D := P.F.g D
  y := P.y
  away := P.away
  coeff_ne := fun h => hd (P.F.g.injective (h.trans (map_zero P.F.g).symm))
  coeff_unit := by rw [P.F.ord_map _ hd,hu,mul_zero]
  coeff_sign := P.F.unit_map _ hd hu
  equation := P.equation

end Closed
end TwistCompatibility.Genus2.Local.Star
