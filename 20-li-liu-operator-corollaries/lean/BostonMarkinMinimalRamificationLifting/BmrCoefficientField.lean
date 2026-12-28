import BostonMarkinMinimalRamificationLifting.BmrRestrictedPower
import BostonMarkinMinimalRamificationLifting.BmrFiniteWords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {c m n : ℕ}

def constantSeries (R ι : Type) [CommRing R] : R →+* Words R ι where
  toFun r := times r delta
  map_one' := by
    funext w
    exact one_mul (delta w)
  map_zero' := by
    funext w
    exact zero_mul (delta w)
  map_add' r s := by
    funext w
    exact add_mul r s (delta w)
  map_mul' r s := by
    change times (r*s) delta = convolution (times r delta) (times s delta)
    rw [conv_scale,conv_left_id]
    funext w
    exact mul_assoc r s (delta w)

theorem magnus_char (p : ℕ) [Fact p.Prime] [CharP R p] [Nontrivial R] :
    CharP (Magnus R ι c) p := by
  have : Nontrivial (Magnus R ι c) := by
    refine ⟨⟨1,0,?_⟩⟩
    intro he
    have hh := congrArg (constantTerm (R := R) (ι := ι) (c := c)) he
    rw [map_one,map_zero] at hh
    exact one_ne_zero hh
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  let e : R →+* Magnus R ι c := (cut c).comp (constantSeries R ι)
  simpa only [map_natCast,map_zero] using congrArg e (CharP.cast_eq_zero R p)

theorem finite_principal {p : ℕ} [Fact p.Prime] [Finite ι] (c : ℕ) :
    Finite (zassenhaus (ZMod p) ι c 1) ∧ IsPGroup p (zassenhaus (ZMod p) ι c 1) := by
  have := magnus_char (R := ZMod p) (ι := ι) (c := c) p
  exact ⟨inferInstance, unit_p_group p⟩

end BostonMarkinMinimalRamificationLifting

end
