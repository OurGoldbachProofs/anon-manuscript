import TwistCompatibility.Genus2.NonSplit.Action

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

open Polynomial
variable {K E I : Type} [Field K] [Field E] [Algebra K E] [Fintype I]
variable {f : I → K[X]} {q : Bool}

theorem unit_mk {g u : K[X]} (h : IsCoprime g u) : IsUnit (AdjoinRoot.mk u g) := by
  obtain ⟨a,b,e⟩ := h
  have t := congrArg (AdjoinRoot.mk u) e
  rw [map_add,map_mul,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one,mul_comm] at t
  exact isUnit_iff_exists_inv.mpr ⟨_,t⟩

theorem unit_x {u : K[X]} {x c : K} (hx : eval x u ≠ 0) (hc : c ≠ 0) :
    IsUnit (AdjoinRoot.mk u (C c * (C x-X))) := by
  have h : IsCoprime (X - C x) (C (eval x u)) :=
    ⟨0,C (eval x u)⁻¹,by rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hx,C_1]⟩
  obtain ⟨a,ha⟩ := X_sub_C_dvd_sub_C_eval (p := u) (a := x)
  have ht := h.add_mul_left_right a
  rw [← ha,add_sub_cancel] at ht
  rw [map_mul,← neg_sub]
  exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).map _).mul (unit_mk ht.neg_left)

abbrev AlgebraUnits (f : I → K[X]) := (AdjoinRoot (∏ i, f i))ˣ

/-- Use c = d for a quintic and ratios with c = 1 for a sextic. -/
def abscissa (f : I → K[X]) (x c : K) (hx : eval x (∏ i, f i) ≠ 0) (hc : c ≠ 0) :
    AlgebraUnits f := (unit_x hx hc).unit

theorem abscissa_eval (h : Pairwise (fun i j => IsCoprime (f i) (f j))) (x c : K)
    (hx : eval x (∏ i, f i) ≠ 0) (hc : c ≠ 0) (i : I) :
    (units f h (abscissa f x c hx hc) i).val =
      AdjoinRoot.of (f i) c * (AdjoinRoot.of (f i) x - AdjoinRoot.root (f i)) := by
  rw [abscissa,units_eval f h _ (C c * (C x-X)) (unit_x hx hc).unit_spec,map_mul,map_sub]
  rfl

/-- Componentwise evaluation with replacement at the zeros of g. -/
def corrected (f : I → K[X]) (g w : K[X]) (i : I) : AdjoinRoot (f i) := by
  classical
  exact if AdjoinRoot.mk (f i) g = 0 then AdjoinRoot.mk (f i) w else AdjoinRoot.mk (f i) g

def regular (h : Pairwise (fun i j => IsCoprime (f i) (f j))) (g w : K[X])
    (hw : ∀ i, IsUnit (corrected f g w i)) : AlgebraUnits f :=
  (units f h).symm fun i => (hw i).unit

theorem regular_eval (h : Pairwise (fun i j => IsCoprime (f i) (f j))) (g w : K[X])
    (hw : ∀ i, IsUnit (corrected f g w i)) (i : I) :
    (units f h (regular h g w hw) i).val = corrected f g w i := by
  rw [regular,MulEquiv.apply_symm_apply]
  exact (hw i).unit_spec

namespace Roots
variable (R : Roots f q E)

abbrev Classes (f : I → K[X]) := (i : I) → squareClasses (AdjoinRoot (f i))

/-- One character for each factor. Any normalization of the discrete
valuation in a ramified factor is allowed. -/
def readBits (χ : (i : I) → squareClasses (AdjoinRoot (f i)) → F)
    (a : Classes f) (infty : F) (j : Fin 6) : F :=
  (R.component j).elim infty (fun i => χ i (a i))

theorem read_constant (χ : (i : I) → squareClasses (AdjoinRoot (f i)) → F)
    (a : Classes f) (infty : F) (g : E ≃ₐ[K] E) (j : Fin 6) :
    R.readBits χ a infty (R.action g j) = R.readBits χ a infty j := by
  rw [readBits,readBits,constant_on_orbits]

theorem etale_invariant (χ : (i : I) → squareClasses (AdjoinRoot (f i)) → F)
    (u : AlgebraUnits f) (infty : F)
    (he : R.readBits χ (classes f R.coprime u) infty ∈ EvenWords) :
    cut ⟨_,he⟩ ∈ invariants R.action := by
  rw [mem_invariants]
  intro g i
  rw [normalize,normalize]
  exact congrArg (· + _) (R.read_constant _ _ _ g i)

end Roots

end TwistCompatibility.Genus2.NonSplit
