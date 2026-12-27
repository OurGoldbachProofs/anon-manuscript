import TranscendentalK3AndEtaleBrauerObstructions.TkeOverlap
import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionRamified
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceBrauer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Sextic
open Surface

structure Point (F : Type) [Field F] where
  x : F
  y : F
  z : F
  w : F
  base : Base x y z
  eqn : w^2 = form x y z

def origin (F : Type) [Field F] : Point F :=
  ⟨1,0,0,1,by simp [Base],by norm_num [form]⟩

theorem everywhere :
    Nonempty (Point ℚ) ∧ Nonempty (Point ℝ) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Point ℚ_[p]) :=
  ⟨⟨origin ℚ⟩,⟨origin ℝ⟩,fun _ _ => ⟨origin _⟩⟩

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem liftFive : ∃ w : ℚ_[5], w^2 = -150 := by
  obtain ⟨r,hr⟩ := root_unit (p := 5) (by decide) (a := -6)
    (by rw [map_neg,map_ofNat]; decide +kernel)
    (by rw [map_neg,map_ofNat]; exact ⟨2,by decide +kernel⟩)
  have e := congrArg (fun x : ℤ_[5] => (x:ℚ_[5])) hr
  rw [PadicInt.coe_pow,PadicInt.coe_neg,show ((6:ℤ_[5]):ℚ_[5]) = 6 by simpa using PadicInt.coe_natCast (p := 5) 6] at e
  refine ⟨5*r,?_⟩
  rw [mul_pow,e]
  norm_num

noncomputable def second : Point ℚ_[5] :=
  ⟨0,1,0,liftFive.choose,by simp [Base],by rw [liftFive.choose_spec]; norm_num [form]⟩

theorem originChart (F : Type) [Field F] :
    Chart (origin F).x (origin F).y (origin F).z 1 (-1) := by
  refine ⟨isUnit_one,isUnit_one.neg,.inl ?_⟩
  norm_num [origin,qa,ab]

theorem secondChart : Chart second.x second.y second.z (-3) (-15) := by
  refine ⟨isUnit_iff_ne_zero.mpr (by norm_num),isUnit_iff_ne_zero.mpr (by norm_num),.inr (.inl ?_)⟩
  norm_num [second,qb,ab]

theorem split (F : Type) [Field F] [CharZero F] :
    Nonempty (QAlg (1:F) (-1) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :=
  ⟨splitQuaternion 1 one_ne_zero (by simp) (by simp)⟩

theorem noNorm (s t : ℚ_[5]) : (-3:ℚ_[5]) ≠ s^2-(-15)*t^2 := by
  have ev : (-15 : ℤ_[5]).valuation = 1 := by
    have e := int_val (p := 5) (-15)
    norm_num [Nat.factorization] at e
    exact e
  have ns : ¬IsSquare (PadicInt.toZMod (-3:ℤ_[5])) := by
    rw [map_neg,map_ofNat]
    rintro ⟨r,h⟩
    exact (by decide +kernel : ∀ u : ZMod 5, -3 ≠ u*u) r h
  have e := ramified_not_norm ev ns s t
  rw [PadicInt.coe_neg,PadicInt.coe_neg,show ((3:ℤ_[5]):ℚ_[5]) = 3 by simpa using PadicInt.coe_natCast (p := 5) 3,
    show ((15:ℤ_[5]):ℚ_[5]) = 15 by simpa using PadicInt.coe_natCast (p := 5) 15] at e
  exact e

theorem nonsplit :
    ¬ Nonempty (QAlg (-3:ℚ_[5]) (-15) ≃ₐ[ℚ_[5]] Matrix (Fin 2) (Fin 2) ℚ_[5]) := by
  rintro ⟨e⟩
  obtain ⟨s,t,h⟩ := split_to_norm (by norm_num : (-15:ℚ_[5]) ≠ 0)
    ((QuaternionAlgebra.swapEquiv (-15) (-3)).trans e)
  exact noNorm s t h

theorem division {F : Type*} [Field F] [NeZero (2:F)] {m b : F} (hm : m ≠ 0) (hb : b ≠ 0)
    (ns : ¬ Nonempty (QAlg m b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)) :
    ∀ q : QAlg m b, q ≠ 0 → IsUnit q := by
  have h : ¬IsSquare m := by
    rintro ⟨r,hr⟩
    exact ns ⟨splitQuaternion r hm (by rw [sq,← hr]) hb⟩
  intro q hq
  have hn : reducedNorm q ≠ 0 := by
    intro eq
    unfold reducedNorm at eq
    let t := q.imJ^2 - m*q.imK^2
    have ht : t ≠ 0 := by
      intro e
      obtain ⟨hj,hk⟩ := norm_anis h e
      obtain ⟨hr,hi⟩ := norm_anis h (a := q.re) (c := q.imI) (by simpa [hj,hk] using eq)
      exact hq (QuaternionAlgebra.ext hr hi hj hk)
    apply ns
    rw [split_iff_norm hm hb]
    refine ⟨(q.re*q.imJ-m*q.imI*q.imK)/t,(q.imI*q.imJ-q.re*q.imK)/t,?_⟩
    rw [div_pow,div_pow,← mul_div_assoc,← sub_div,eq_div_iff (pow_ne_zero 2 ht)]
    unfold t
    linear_combination -(q.imJ^2-m*q.imK^2)*eq
  have e : (reducedNorm q)⁻¹ • star q * q = 1 := by
    rw [smul_mul_assoc,conjugate_product,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have e' : q * ((reducedNorm q)⁻¹ • star q) = 1 := by
    have k : q * star q = star q * q := by apply QuaternionAlgebra.ext <;> simp <;> ring
    rw [mul_smul_comm,k,← smul_mul_assoc,e]
  exact ⟨⟨q,_,e',e⟩,rfl⟩

theorem localValues :
    invariant (1:ℚ_[5]) (-1) = 0 ∧ invariant (-3:ℚ_[5]) (-15) = 1/2 ∧
    ∀ q : QAlg (-3:ℚ_[5]) (-15), q ≠ 0 → IsUnit q := by
  exact ⟨ite_eq_left (split _),ite_eq_right nonsplit,division (by norm_num) (by norm_num) nonsplit⟩

end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
