import CernySynchronizingAndSpectralDescentSystems.CsaProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem unit_positive : (0 : K) < unitBox := Nat.cast_pos.mpr (by decide)

theorem box_rates (P : Profile K) (c C r : ℕ) (hlo : (c : K) ≤ P.x)
    (hhi : P.x ≤ C) (hr : (r : K) ≤ P.y) (hu : C ≤ unitBox) :
    P.k ≤ (topDiv (C*C) (2*unitBox) : K) ∧
    (↑((unitBox+r)/3) : K) ≤ P.a ∧
    P.g ≤ (topDiv (2*C*C*unitBox+(unitBox^2-c^2)*(unitBox-2*((unitBox+r)/3)))
      (2*unitBox^2) : K) := by
  let a := (unitBox+r)/3
  have hU : (0 : K) < unitBox := unit_positive
  have hx := (Nat.cast_nonneg _).trans hlo
  have hx' := hhi.trans (Nat.cast_le.mpr hu)
  have hs := pow_le_pow_left₀ hx hhi 2
  have ha : (a : K) ≤ P.a := by
    have h : 3*(a : K) ≤ unitBox+r := by exact_mod_cast Nat.mul_div_le (unitBox+r) 3
    linarith only [h,P.mean,hr]
  refine ⟨?_,ha,?_⟩
  · apply le_of_mul_le_mul_left _ (show (0 : K) < 2*unitBox by linarith only [hU])
    rw [P.scale]
    apply hs.trans
    rw [sq]
    exact_mod_cast ceil_mul (C*C) (2*unitBox) (by decide)
  have hc := (Nat.cast_le (α := K)).mp (hlo.trans hx')
  have hc' : c^2 ≤ unitBox^2 := Nat.pow_le_pow_left hc _
  have ha' : 2*a ≤ unitBox := by
    have hm := (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : K) ≤ 2)).trans P.a2
    exact_mod_cast hm
  have hp : (0 : K) < 2*unitBox^2 := mul_pos (by norm_num) (pow_pos hU _)
  apply le_of_mul_le_mul_left _ hp
  rw [P.gap]
  apply le_trans _ (Nat.cast_le (α := K) |>.mpr
    (ceil_mul (2*C*C*unitBox+(unitBox^2-c^2)*(unitBox-2*a)) (2*unitBox^2) (by decide))
    |>.trans (le_of_eq (by push_cast; rfl)))
  rw [Nat.cast_add,Nat.cast_mul (unitBox^2-c^2),Nat.cast_sub hc',Nat.cast_sub ha']
  push_cast
  have hi := pow_le_pow_left₀ (Nat.cast_nonneg _) (hlo.trans hx') 2
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_right hs hU.le]
  · apply mul_le_mul (sub_le_sub_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hlo 2) _)
    · linarith only [ha]
    · exact sub_nonneg.mpr P.a2
    · exact sub_nonneg.mpr hi

theorem extra_cap (P : Profile K) (C R L : ℕ) (hx : 0 ≤ P.x)
    (hx' : P.x ≤ C) (hy : 0 ≤ P.y) (hy' : P.y ≤ R)
    (hr : 2*R ≤ unitBox) (hl : P.s ≤ L) :
    P.E ≤ (↑(R*min (6*L) (unitBox-R + topDiv ((5*unitBox+R)*C*C) (unitBox^2))) : K) := by
  let V := topDiv ((5*unitBox+R)*C*C) (unitBox^2)
  have hU : (0 : K) < unitBox := unit_positive
  have hr' : 2*(R : K) ≤ unitBox := by exact_mod_cast hr
  have hcap : (5*unitBox+(R : K))*C*C ≤ unitBox^2*(V : K) := by
    exact_mod_cast ceil_mul ((5*unitBox+R)*C*C) (unitBox^2) (by decide)
  rw [Nat.cast_mul,Nat.cast_min,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · rw [Nat.cast_mul]
    push_cast
    have h := mul_le_mul_of_nonneg_left hl hy
    linarith only [P.first,h,mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg L)]
  · rw [Nat.cast_add,Nat.cast_sub (show R ≤ unitBox by omega)]
    have hpoly : P.y*(unitBox-P.y) ≤ (R : K)*(unitBox-R) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hy')
        (show 0 ≤ (unitBox : K)-R-P.y by linarith only [hr',hy'])]
    have hq : P.y*(5*unitBox+P.y)*P.x^2 ≤ (R : K)*(5*unitBox+R)*C^2 := by
      have h := mul_le_mul hy' (add_le_add_right hy' (5*(unitBox : K)))
        (show 0 ≤ 5*(unitBox : K)+P.y by linarith only [hU,hy]) (Nat.cast_nonneg _)
      exact mul_le_mul h (pow_le_pow_left₀ hx hx' _) (sq_nonneg _) (mul_nonneg
        (Nat.cast_nonneg _) (by linarith only [hU,Nat.cast_nonneg (α := K) R]))
    apply le_of_mul_le_mul_left _ (pow_pos hU 2)
    linarith only [P.second,hq,mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_right hpoly (sq_nonneg (unitBox : K))]

end CernySynchronizingAndSpectralDescentSystems
