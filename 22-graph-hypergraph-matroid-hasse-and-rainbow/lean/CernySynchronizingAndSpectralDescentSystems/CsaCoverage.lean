import CernySynchronizingAndSpectralDescentSystems.CsaBoxes
import CernySynchronizingAndSpectralDescentSystems.CsaKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K]

def encloses (x : K) (lo hi : ℕ) : Prop :=
  lo ≤ x * (unitBox : K) ∧ x * (unitBox : K) ≤ hi

def inside (x : K) (lo hi a b : ℕ) : Prop :=
  lo ≤ a ∧ b ≤ hi ∧ encloses x a b

theorem bisect [IsStrictOrderedRing K] {x : K} {lo hi : ℕ} (h : encloses x lo hi) :
    lo ≤ (lo+hi)/2 ∧ (lo+hi)/2 ≤ hi ∧
    (encloses x lo ((lo+hi)/2) ∨ encloses x ((lo+hi)/2) hi) := by
  have he : lo ≤ hi := Nat.cast_le.mp (h.1.trans h.2)
  refine ⟨by omega,by omega,?_⟩
  rcases le_total (x*(unitBox : K)) (((lo+hi)/2 : ℕ) : K) with hl | hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩

theorem inside_mono {x : K} {lo hi u v a b : ℕ} (h : inside x u v a b)
    (hu : lo ≤ u) (hv : v ≤ hi) : inside x lo hi a b :=
  ⟨hu.trans h.1,h.2.1.trans hv,h.2.2⟩

variable [IsStrictOrderedRing K]

theorem covered_point (x y z : K) (n c C r R l L : ℕ)
    (hx : encloses x c C) (hy : encloses y r R) (hz : encloses z l L)
    (pass : coverBox n c C r R l L = true) :
    ∃ a b d e p q, inside x c C a b ∧ inside y r R d e ∧ inside z l L p q ∧
      cutBox a b d e p q = true := by
  induction n generalizing c C r R l L with
  | zero => simp [coverBox] at pass
  | succ n ih =>
    rw [coverBox] at pass
    split at pass
    · exact ⟨c,C,r,R,l,L,⟨le_rfl,le_rfl,hx⟩,⟨le_rfl,le_rfl,hy⟩,⟨le_rfl,le_rfl,hz⟩,
        by assumption⟩
    split at pass
    · obtain ⟨hu,hv,hl|hr⟩ := bisect hx
      · obtain ⟨a,b,d,e,p,q,h,j,k,t⟩ :=
          ih _ _ _ _ _ _ hl hy hz (Bool.and_eq_true_iff.mp pass).1
        exact ⟨a,b,d,e,p,q,inside_mono h le_rfl hv,j,k,t⟩
      · obtain ⟨a,b,d,e,p,q,h,j,k,t⟩ :=
          ih _ _ _ _ _ _ hr hy hz (Bool.and_eq_true_iff.mp pass).2
        exact ⟨a,b,d,e,p,q,inside_mono h hu le_rfl,j,k,t⟩
    split at pass
    · obtain ⟨hu,hv,hl|hr⟩ := bisect hy
      · obtain ⟨a,b,d,e,p,q,h,j,k,t⟩ :=
          ih _ _ _ _ _ _ hx hl hz (Bool.and_eq_true_iff.mp pass).1
        exact ⟨a,b,d,e,p,q,h,inside_mono j le_rfl hv,k,t⟩
      · obtain ⟨a,b,d,e,p,q,h,j,k,t⟩ :=
          ih _ _ _ _ _ _ hx hr hz (Bool.and_eq_true_iff.mp pass).2
        exact ⟨a,b,d,e,p,q,h,inside_mono j hu le_rfl,k,t⟩
    · obtain ⟨hu,hv,hl|hr⟩ := bisect hz
      · obtain ⟨a,b,d,e,p,q,h,j,k,t⟩ :=
          ih _ _ _ _ _ _ hx hy hl (Bool.and_eq_true_iff.mp pass).1
        exact ⟨a,b,d,e,p,q,h,j,inside_mono k le_rfl hv,t⟩
      · obtain ⟨a,b,d,e,p,q,h,j,k,t⟩ :=
          ih _ _ _ _ _ _ hx hy hr (Bool.and_eq_true_iff.mp pass).2
        exact ⟨a,b,d,e,p,q,h,j,inside_mono k hu le_rfl,t⟩

theorem compact_cover (c ρ L : K)
    (hc : 21/10000 ≤ c) (hc' : c ≤ 204/1000) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/2)
    (hl : 0 ≤ L) (hl' : L ≤ 1/4) :
    ∃ a b d e p q, inside c (21*unitBox/10000) (204*unitBox/1000) a b ∧
      inside ρ 0 (unitBox/2) d e ∧ inside L 0 (unitBox/4) p q ∧ cutBox a b d e p q = true := by
  apply covered_point c ρ L 34 _ _ _ _ _ _ _ _ _ compact_verified
  · unfold encloses unitBox
    norm_num
    constructor <;> linarith
  · unfold encloses unitBox
    norm_num
    constructor <;> linarith
  · unfold encloses unitBox
    norm_num
    constructor <;> linarith

theorem row_monotone (R r p q lam excess : K) (hr : r ≤ R) (hp : p ≤ 2*r)
    (hq : q ≤ p) (hr0 : 0 ≤ r)
    (he : 2*excess ≤ q*R + lam) :
    (r^2 - p*r - lam)/2 ≤ R^2/2 - excess := by
  linarith only [he,mul_le_mul_of_nonneg_right hq (hr0.trans hr),
    mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ R+r-p by linarith only [hp,hr])]

end CernySynchronizingAndSpectralDescentSystems
