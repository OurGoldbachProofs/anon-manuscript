import TranscendentalK3AndEtaleBrauerObstructions.TkeBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Pencil
variable {F : Type*} [Field F] [CharZero F] {r : F}

theorem simplifyEven (h : r^2=2) :
    labels (-2) r = ![0,1,1/2,6/7 - 2*r/7,2*r/7 + 6/7] := by
  have e : (1+(-2)+2*r)*(1+(-2)-2*r) = -7 := by linear_combination -4*h
  have nz := mul_ne_zero_iff.mp (e.trans_ne (by norm_num))
  have a := nz.1
  have b := nz.2
  unfold labels
  have x : ((-2)+2*r)/(1+(-2)+2*r) = 6/7 - 2*r/7 := by
    rw [div_eq_iff a]
    linear_combination 4/7*h
  have y : ((-2)-2*r)/(1+(-2)-2*r) = 2*r/7 + 6/7 := by
    rw [div_eq_iff b]
    linear_combination 4/7*h
  rw [x,y]

theorem pairEven01  :
    safe (0 : F) (1) := by
  norm_num [safe]

theorem pairEven02  :
    safe (0 : F) (1/2) := by
  norm_num [safe]

theorem pairEven03 (h : r^2=2) :
    safe (0 : F) (6/7 - 2*r/7) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (-r/2 - 3/2)*e + (1/7)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (r/48 + 5/24)*e + (-r/588 - 1/147)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (16*r/34087 + 489/34087)*e + (256/238609)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (20*r/80887 + 753/80887)*e + (400/566209)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (24*r/164311 + 1073/164311)*e + (576/1150177)*h

theorem pairEven04 (h : r^2=2) :
    safe (0 : F) (2*r/7 + 6/7) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (r/2 - 3/2)*e + (1/7)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (5/24 - r/48)*e + (r/588 - 1/147)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (489/34087 - 16*r/34087)*e + (256/238609)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (753/80887 - 20*r/80887)*e + (400/566209)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (1073/164311 - 24*r/164311)*e + (576/1150177)*h

theorem pairEven12  :
    safe (1 : F) (1/2) := by
  norm_num [safe]

theorem pairEven13 (h : r^2=2) :
    safe (1 : F) (6/7 - 2*r/7) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (2*r - 1)*e + (-4/7)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (205/857 - 4*r/857)*e + (16*r/41993 - 804/41993)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (18*r/43279 + 551/43279)*e + (324/302953)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (22*r/98039 + 829/98039)*e + (484/686273)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (26*r/193031 + 1163/193031)*e + (676/1351217)*h

theorem pairEven14 (h : r^2=2) :
    safe (1 : F) (2*r/7 + 6/7) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (-2*r - 1)*e + (-4/7)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (4*r/857 + 205/857)*e + (-16*r/41993 - 804/41993)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (551/43279 - 18*r/43279)*e + (324/302953)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (829/98039 - 22*r/98039)*e + (484/686273)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (1163/193031 - 26*r/193031)*e + (676/1351217)*h

theorem pairEven23 (h : r^2=2) :
    safe (1/2 : F) (6/7 - 2*r/7) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (8*r + 10)*e + (-16/7)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (160*r/14369 + 3364/14369)*e + (-640*r/704081 - 11856/704081)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (17*r/38546 + 260/19273)*e + (289/269822)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (3*r/12751 + 113/12751)*e + (9/12751)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (25*r/178382 + 559/89191)*e + (625/1248674)*h

theorem pairEven24 (h : r^2=2) :
    safe (1/2 : F) (2*r/7 + 6/7) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (10 - 8*r)*e + (-16/7)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (3364/14369 - 160*r/14369)*e + (640*r/704081 - 11856/704081)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (260/19273 - 17*r/38546)*e + (289/269822)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (113/12751 - 3*r/12751)*e + (9/12751)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (559/89191 - 25*r/178382)*e + (625/1248674)*h

theorem pairEven34 (h : r^2=2) :
    safe (6/7 - 2*r/7 : F) (2*r/7 + 6/7) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (-7*r/8)*e + (-1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (49/228)*e + (-4/57)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (7/541)*e + (4/3787)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (7/817)*e + (4/5719)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (7/1149)*e + (4/8043)*h

set_option maxHeartbeats 1600000 in
theorem goodEven (h : r^2=2) : Good (labels (-2) r) := by
  rw [simplifyEven h]
  intro i j ne
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact (pairEven01 (F := F))
  · exact (pairEven02 (F := F))
  · exact (pairEven03 h)
  · exact (pairEven04 h)
  · exact (pairEven01 (F := F)).rev
  · exact (ne rfl).elim
  · exact (pairEven12 (F := F))
  · exact (pairEven13 h)
  · exact (pairEven14 h)
  · exact (pairEven02 (F := F)).rev
  · exact (pairEven12 (F := F)).rev
  · exact (ne rfl).elim
  · exact (pairEven23 h)
  · exact (pairEven24 h)
  · exact (pairEven03 h).rev
  · exact (pairEven13 h).rev
  · exact (pairEven23 h).rev
  · exact (ne rfl).elim
  · exact (pairEven34 h)
  · exact (pairEven04 h).rev
  · exact (pairEven14 h).rev
  · exact (pairEven24 h).rev
  · exact (pairEven34 h).rev
  · exact (ne rfl).elim

end Pencil
end TranscendentalK3AndEtaleBrauerObstructions
