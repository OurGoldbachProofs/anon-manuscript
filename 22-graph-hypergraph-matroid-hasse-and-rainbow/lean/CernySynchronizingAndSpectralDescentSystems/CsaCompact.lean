import CernySynchronizingAndSpectralDescentSystems.CsaEnvelopes
import CernySynchronizingAndSpectralDescentSystems.CsaPropagation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem credit_le (x : K) (C h : ℕ) (hx : x ≤ C) (hu : C ≤ unitBox) :
    (gainBox C h : K) ≤ credit x h := by
  rw [cast_credit C h hu]
  have hU : (0 : K) < unitBox := unit_positive
  have hq : (unitBox : K)/6-h ≤ unitBox/4-h := by linarith only [hU]
  have hs := pow_le_pow_left₀ (le_max_left _ _) (max_le_max (le_refl (0 : K)) hq) 2
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hs)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx _) (by norm_num)

theorem area_envelope (P : Profile K) (c C R L h : ℕ)
    (hlo : (c : K) ≤ P.x) (hhi : P.x ≤ C)
    (hy : 0 ≤ P.y) (hy' : P.y ≤ R) (hl : P.s ≤ L)
    (hu : 5*C ≤ 2*unitBox) (hr : 2*R ≤ unitBox) (hh : P.H ≤ h) :
    4*c*(unitBox+c)*unitBox+c*(2*unitBox-5*C)^2 + gainBox C h ≤
    4*(unitBox-c)*R*min (6*L) (unitBox-R+topDiv ((5*unitBox+R)*C*C) (unitBox^2)) +
      19*(unitBox/1250)*unitBox^2 := by
  let extra := R * min (6*L) (unitBox-R+topDiv ((5*unitBox+R)*C*C) (unitBox^2))
  have hU : (0 : K) < unitBox := unit_positive
  have hx := (Nat.cast_nonneg _).trans hlo
  have hxu : P.x ≤ unitBox := hhi.trans (Nat.cast_le.mpr (by omega))
  have h1 := mul_le_mul hlo (add_le_add_right hlo (unitBox : K))
    (add_nonneg hU.le (Nat.cast_nonneg _)) hx
  have h2 : 5*(C : K) ≤ 2*unitBox := by exact_mod_cast hu
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h2) (show
    2*(unitBox : K)-5*C ≤ 2*unitBox-5*P.x by linarith only [hhi]) 2
  have h4 := mul_le_mul hlo h3 (sq_nonneg _) hx
  have h5 : (unitBox-P.x)*P.E ≤ (unitBox-(c : K))*extra := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (extra_cap P C R L hx hhi hy hy' hr hl) (sub_nonneg.mpr hxu))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hlo _) (Nat.cast_nonneg _)
  have hc := (Nat.cast_le (α := K)).mp (hlo.trans hxu)
  have ht : (↑(unitBox/1250 : ℕ) : K) = unitBox/1250 := by norm_num [unitBox]
  rw [mul_assoc (4*(unitBox-c)) R, ← Nat.cast_le (α := K)]
  change (↑(_ + gainBox C h) : K) ≤ (↑(4*(unitBox-c)*extra + 19*(unitBox/1250)*unitBox^2 : ℕ) : K)
  push_cast [Nat.cast_sub hu,Nat.cast_sub hc]
  rw [ht]
  linarith only [P.needed _ hh,credit_le P.x C h hhi (by omega),h5,h4,
    mul_le_mul_of_nonneg_right h1 hU.le]

theorem no_cut (P : Profile K) (c C r R l L : ℕ)
    (hlo : (c : K) ≤ P.x) (hhi : P.x ≤ C)
    (hy : (r : K) ≤ P.y) (hy' : P.y ≤ R)
    (hl : (l : K) ≤ P.s) (hl' : P.s ≤ L)
    (hu : 5*C ≤ 2*unitBox) (hr : 2*R ≤ unitBox) :
    cutBox c C r R l L = false := by
  obtain ⟨hk,ha,hg⟩ := box_rates P c C r hlo hhi hy (by omega)
  have dual := area_envelope P c C R L
  let k := topDiv (C*C) (2*unitBox)
  let a := (unitBox+r)/3
  let g := topDiv (2*C*C*unitBox+(unitBox^2-c^2)*(unitBox-2*a)) (2*unitBox^2)
  have h0 : l ≤ 2*k+g := by
    have hh := hl.trans (P.speed.trans (add_le_add (mul_le_mul_of_nonneg_left hk
      (by norm_num : (0 : K) ≤ 2)) hg))
    exact_mod_cast hh
  have h1 : P.H ≤ (↑(2*L+g) : K) := by
    push_cast
    exact P.ceiling.trans (add_le_add (mul_le_mul_of_nonneg_left hl' (by norm_num)) hg)
  unfold cutBox
  dsimp only
  split
  · exact (h0.not_gt (by assumption)).elim
  exact propagate P C r l L k a g _ _ hy hl hl' hk ha hg
    (fun h => dual h hlo hhi ((Nat.cast_nonneg _).trans hy) hy' hl' hu hr)
    9 0 unitBox _ P.init.le h1

theorem compact_exclusion (P : Profile K) (c y s : K)
    (xval : P.x = c*unitBox) (yval : P.y = y*unitBox) (sval : P.s = s*unitBox)
    (hc : 21/10000 ≤ c) (hc' : c ≤ 204/1000) (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (hs : 0 ≤ s) (hs' : s ≤ 1/4) : False := by
  obtain ⟨b,B,r,R,l,L,⟨_,hB,lo,hi⟩,⟨_,hR,rlo,rhi⟩,⟨_,_,llo,lhi⟩,hit⟩ :=
    compact_cover c y s hc hc' hy hy' hs hs'
  rw [← xval] at lo hi
  rw [← yval] at rlo rhi
  rw [← sval] at llo lhi
  rw [no_cut P b B r R l L lo hi rlo rhi llo lhi (by omega) (by omega)] at hit
  contradiction

end CernySynchronizingAndSpectralDescentSystems
