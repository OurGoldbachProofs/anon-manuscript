import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.IsogenyTransport

/-- If g after f is multiplication by n, a nonzero modular obstruction
remains nonzero on the other side when n acts injectively. -/
theorem transport {A B T : Type} (f : A → B) (dual : B → A)
    (mul : T → T) (zero : T) (inj : Function.Injective mul) (hz : mul zero = zero)
    (χ : A → T) (rel : ∀ x, χ (dual (f x)) = mul (χ x))
    (nt : ∃ x, χ x ≠ zero) (S : Set B) (kill : ∀ b ∈ S, χ (dual b) = zero) :
    (∃ y, (χ ∘ dual) y ≠ zero) ∧ ∀ y ∈ S, (χ ∘ dual) y = zero := by
  refine ⟨?_, kill⟩
  obtain ⟨x,h⟩ := nt
  refine ⟨f x, ?_⟩
  rw [Function.comp_apply, rel]
  exact fun he => h (inj (he.trans hz.symm))

theorem rank_descent (u v n : Nat) (hu : u ≤ 5) (hv : v ≤ 2)
    (lo : 6 ≤ n) (rel : u + v = n+1) : n = 6 ∧ u = 5 ∧ v = 2 := by omega

theorem regulator (x y : ℚ) (h : (3:ℚ)^6*x = (3^2)^2*y) : y = 9*x := by
  linarith

def tenth (r t p m : ℚ) := r/(48^2*t^2)*(p^3/(8*m))^6

theorem compare (r p m : ℚ) : tenth (9*r) 1 p m = 81*tenth r 3 p m := by
  unfold tenth
  ring

theorem upper_at_source :
    tenth (31972/10000) 3 (22/7) (15293/1000) < (183/1000)^10 := by
  norm_num [tenth]

theorem lower_at_target :
    (282/1000)^10 < tenth (9*(31968/10000)) 1 (314/100) (15294/1000) := by
  norm_num [tenth]

theorem upper_for_list :
    tenth (468/1000) 1 (22/7) (15293/1000) < (188/1000)^10 := by
  norm_num [tenth]

theorem lower_for_list :
    (186/1000)^10 < tenth (462/1000) 1 (314/100) (15294/1000) := by
  norm_num [tenth]

theorem density_bounds :
    (22236:ℚ)/100000 < 1/3*(1081/1200)*(5/6)*(8/9)-1/15625 ∧
    (1:ℚ)/3*(1081/1200)*(8/9) < 26692/100000 := by norm_num

theorem crossing {x y z : ℚ} (hx : x < 183/1000)
    (hy : 22236/100000 < y) (hy' : y < 26692/100000)
    (hz : 282/1000 < z) : x < y ∧ y < z := by constructor <;> linarith

theorem normal_form :
    (2:ℤ)*1517518911 + 2074177 + 1 = 3037112000 ∧
    (3:ℤ)*2074177^2 - 2*2074177 - 20482703454722 - 1517518911 =
      (-2495)*3037112000 ∧
    (-4989:ℤ)^3-27*3037112000 = -206178837669 := by norm_num

theorem multiplicative_prime :
    3037112000 % 29 = 0 ∧ 3037112000 % (29^2) ≠ 0 ∧ 4989 % 29 ≠ 0 ∧
    206178837669 % 29 ≠ 0 ∧ 28 % 3 ≠ 0 := by decide

theorem carrier_count :
    11*10^2*12 - 1 - 12*(11^2-11-1) = (11*1081 : Nat) := by decide

end AbelianArtinAllG.IsogenyTransport

#print axioms AbelianArtinAllG.IsogenyTransport.transport
#print axioms AbelianArtinAllG.IsogenyTransport.rank_descent
#print axioms AbelianArtinAllG.IsogenyTransport.regulator
#print axioms AbelianArtinAllG.IsogenyTransport.compare
#print axioms AbelianArtinAllG.IsogenyTransport.upper_at_source
#print axioms AbelianArtinAllG.IsogenyTransport.lower_at_target
#print axioms AbelianArtinAllG.IsogenyTransport.upper_for_list
#print axioms AbelianArtinAllG.IsogenyTransport.lower_for_list
#print axioms AbelianArtinAllG.IsogenyTransport.density_bounds
#print axioms AbelianArtinAllG.IsogenyTransport.crossing
#print axioms AbelianArtinAllG.IsogenyTransport.normal_form
#print axioms AbelianArtinAllG.IsogenyTransport.multiplicative_prime
#print axioms AbelianArtinAllG.IsogenyTransport.carrier_count
