import BostonMarkinMinimalRamificationLifting.BmrGradedBracket

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {R ι : Type} [CommRing R] {c m n : ℕ}

def lieTerm (a b : Magnus R ι c) : Magnus R ι c := a*b-b*a

theorem bracket_symbol {u v : (Magnus R ι c)ˣ}
    (hu : u ∈ zassenhaus R ι c (m+1)) (hv : v ∈ zassenhaus R ι c (n+1)) :
    filtered (m+1+(n+1)+1)
      ((⁅u,v⁆).val - 1 - lieTerm (u.val-1) (v.val-1)) := by
  have hvu := (zassenhaus R ι c 1).inv_mem ((zassenhaus R ι c 1).mul_mem
    (z_mono (by omega : 1 ≤ n+1) hv) (z_mono (by omega : 1 ≤ m+1) hu))
  rw [z_mem] at hu hv hvu
  unfold lieTerm
  rw [bracket_formula, ← mul_sub_one]
  apply filtered_mul _ hvu
  apply filtered_sub (filtered_mul hu hv)
  rw [add_comm]
  exact filtered_mul hv hu

theorem linear_perturbation (x y a b : Magnus R ι c)
    (ha : filtered m a) (hb : filtered n b) (hc : c < m+n) :
    lieTerm (x+a) (y+b) = lieTerm x y + lieTerm a y + lieTerm x b := by
  have hab := vanishing_layer (filtered_mul ha hb) hc
  have hba := vanishing_layer (filtered_mul hb ha) (show c < n+m by omega)
  unfold lieTerm
  simp only [add_mul,mul_add,hab,hba]
  abel

theorem perturb_left_symbol (x x₁ y b : Magnus R ι (n+1))
    (hx : filtered 2 (x-x₁)) (hb : filtered n b) :
    lieTerm x (y+b) = lieTerm x y + lieTerm x₁ b := by
  have h₁ := vanishing_layer (filtered_mul hx hb) (by omega)
  have h₂ := vanishing_layer (filtered_mul hb hx) (by omega)
  rw [sub_mul, sub_eq_zero] at h₁
  rw [mul_sub, sub_eq_zero] at h₂
  unfold lieTerm
  rw [mul_add, add_mul,h₁,h₂]
  abel

end BostonMarkinMinimalRamificationLifting

end
