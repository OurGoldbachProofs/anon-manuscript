import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.UniversalBreach

def Rem (u v : ℚ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ 2*u+5*v ≤ 3

def Breach (u v : ℚ) : Prop :=
  Rem u v ∧ 14*u+8*v > 9 ∧ u+6*v > 3

def BoxRegion (u v : ℚ) : Prop := Rem u v ∧ 6 < u+13*v

theorem residual_partition {u v : ℚ} (h : Rem u v) :
    ¬ Breach u v ↔ v ≤ 3/7 ∨ (3/7 ≤ v ∧ u+6*v ≤ 3) ∨
      (3 ≤ u+6*v ∧ 14*u+8*v ≤ 9) := by
  constructor
  · intro no
    by_cases hv : v ≤ 3/7
    · exact Or.inl hv
    by_cases hs : u+6*v ≤ 3
    · exact Or.inr (Or.inl ⟨le_of_not_ge hv,hs⟩)
    exact Or.inr (Or.inr ⟨le_of_not_ge hs,le_of_not_gt fun ha => no ⟨h,ha,lt_of_not_ge hs⟩⟩)
  · rintro (h₀ | ⟨_,h₁⟩ | ⟨_,h₂⟩) ⟨_,a,b⟩
    · linarith [h.2.1]
    · linarith
    · linarith

theorem breach_vertices :
    (Rem (7/18) (4/9) ∧ 14*(7/18:ℚ)+8*(4/9)=9 ∧ 2*(7/18:ℚ)+5*(4/9)=3) ∧
    (Rem (15/38) (33/76) ∧ 14*(15/38:ℚ)+8*(33/76)=9 ∧ (15/38:ℚ)+6*(33/76)=3) ∧
    (Rem (3/7) (3/7) ∧ (3/7:ℚ)+6*(3/7)=3 ∧ 2*(3/7:ℚ)+5*(3/7)=3) := by
  norm_num [Rem]

theorem more_vertices :
    Rem (1/3) (1/3) ∧ Rem (4/11) (5/11) ∧ Rem (9/25) (11/25) ∧
    Rem (5/14) (3/7) ∧ Rem (19/53) (23/53) ∧
    (19/53:ℚ)+13*(23/53)=6 ∧ (9/25:ℚ)+6*(11/25)=3 ∧
    14*(4/11:ℚ)+8*(5/11)<9 := by norm_num [Rem]

def tri (x y a b c d : ℚ) : ℚ := ((a-x)*(d-y)-(b-y)*(c-x))/2

theorem areas :
    tri (1/3) (1/3) (3/7) (3/7) (4/11) (5/11) = 1/231 ∧
    tri (7/18) (4/9) (15/38) (33/76) (3/7) (3/7) = 1/6384 ∧
    tri (19/53) (23/53) (3/7) (3/7) (4/11) (5/11) = 3/4081 ∧
    tri (9/25) (11/25) (3/7) (3/7) (4/11) (5/11) = 1/1925 ∧
    (3/4081:ℚ)*231=9/53 ∧ (1/6384:ℚ)*231=11/304 := by norm_num [tri]

theorem surviving_areas :
    tri (1/3) (1/3) (3/7) (3/7) (5/14) (3/7) = 1/294 ∧
    tri (5/14) (3/7) (3/7) (3/7) (9/25) (11/25) = 1/2450 ∧
    tri (9/25) (11/25) (15/38) (33/76) (7/18) (4/9) +
      tri (9/25) (11/25) (7/18) (4/9) (4/11) (5/11) = 91/250800 ∧
    (1/294:ℚ)+1/2450+91/250800=293/70224 ∧
    (293/70224:ℚ)+1/6384=1/231 := by norm_num [tri]

theorem old_penetration {u v : ℚ} (h : Breach u v) : -3/76 < 2*u+5*v-3 := by
  linarith [h.2.1,h.2.2]

theorem box_penetration {u v : ℚ} (h : BoxRegion u v) :
    -6/53 < 2*u+5*v-3 ∧ -27/53 < 14*u+8*v-9 ∧ -2/53 < u+6*v-3 := by
  rcases h with ⟨⟨_,_,h₁,_⟩,h₂⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem inclusion {u v : ℚ} (h : Rem u v) (hs : 3 < u+6*v) :
    BoxRegion u v := by
  refine ⟨h,?_⟩
  linarith [h.2.1]

theorem peeling_room {u v : ℚ} (h : BoxRegion u v) :
    u < v ∧ 3*(1-u-v)<1-u ∧ 1-u-v < (1+v-u)/4 ∧ 1-u-v < (u+v)/3 := by
  rcases h with ⟨⟨_,_,a,b⟩,c⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sawin_points :
    ¬ Breach (11/32) (3/8) ∧ ¬ Breach (3/8) (17/40) ∧
    ¬ Breach (3/8) (23/56) ∧ ¬ Breach (4/11) (5/11) := by
  norm_num [Breach,Rem]

end ExactOddAsymptotic.UniversalBreach
