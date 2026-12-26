import AlgebraicLifting.PolytopeEuler.Lefschetz

/-! Normalization of degree zero by the unit row, including dimension one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.RealStar
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ} {B : TopFan s o}
  {q : U d} {I J : Finset (Idx d)} {j k : Idx d}
  {w z : Row s → ℝ} (p : ChamberPolar B.D)

def unitRow (p : ChamberPolar B.D) := entry p ∅ (fun _ => B.h)

theorem trace_positive : 0 < unitRow p (Star.central B) := by
  have h₀ := central_positive p
  have he : (Star.slots d).piecewise (fun _ => B.h) (Star.central B).val =
      (Star.central B).val := by
    funext l
    cases l using Fin.cases with
    | zero => rw [piecewise_eq_of_notMem _ _ _ (by simp [Star.slots])]
    | succ l => rw [piecewise_eq_of_mem _ _ _ ((slots_mem _).mpr (Fin.succ_ne_zero _))]
                rfl
  unfold entry at h₀
  rw [he] at h₀
  simpa [unitRow,entry] using h₀

abbrev ZeroRow (p : ChamberPolar B.D) (q : U d) := ↥(rowSpace p ∅ q)

def scalar (x : ZeroRow p q) := x.val (Star.central B) / unitRow p (Star.central B)

theorem scalar_spec (x : ZeroRow p q) : scalar p x • unitRow p = x.val := by
  have hspan : rowSpace p ∅ q ≤ Submodule.span ℝ ({unitRow p} : Set (B.Test → ℝ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,rfl⟩
    rw [show standardRow p ∅ q y = unitRow p by
      funext W
      delta standardRow unitRow entry
      apply congrArg p.T; funext i; rw [piecewise_eq_of_notMem _ _ _ (notMem_empty i),piecewise_eq_of_notMem _ _ _ (notMem_empty i)]]
    exact Submodule.subset_span rfl
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (hspan x.property)
  have he : scalar p x = t := by
    rw [scalar,← ht,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ (trace_positive p).ne']
  rwa [he]

def zeroPairing (x y : ZeroRow p q) :=
  scalar p x * scalar p y * unitRow p (Star.central B)

theorem hodge_riemann_zero (x : ZeroRow p q) (hx : x ≠ 0) :
    0 < (-1:ℝ)^0 * zeroPairing p x x := by
  have hs : scalar p x ≠ 0 := by
    intro h
    have e := scalar_spec p x
    rw [h,zero_smul] at e
    exact hx (Subtype.ext e.symm)
  rw [pow_zero,one_mul,zeroPairing,← sq]
  exact mul_pos (sq_pos_of_ne_zero hs) (trace_positive p)

theorem hard_lefschetz_zero (g : Direction B q) (h : I ⊆ J) (hJ : J ⊆ Star.slots d)
    (hi : I.card = 0) : Injective (multiply p g h hJ) := by
  have e := card_eq_zero.mp hi
  subst I
  have he : freeze B hJ (Star.central B) = Star.central B := by
    apply Subtype.ext
    funext l
    cases l using Fin.cases with
    | zero => simp [freeze,piecewise,slot_zero hJ]
    | succ l => delta freeze Star.central; simp [piecewise]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hh : x.val (freeze B hJ (Star.central B)) = 0 :=
    congrFun (congrArg Subtype.val hx) (Star.central B)
  rw [he] at hh
  have hs := scalar_spec p x
  rw [scalar,hh,zero_div,zero_smul] at hs
  exact Subtype.ext hs.symm

theorem strong_one (g : Direction B q) (hd : d = 1) : StrongLefschetz p g := by
  intro I J h hJ he
  have := card_le_card h
  exact hard_lefschetz_zero p g h hJ (by omega)

end AlgebraicLifting.GTheorem.RealStar
