import ExactOddAsymptotic.UniversalBreach.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.UniversalBreach

theorem unit_split (a b c : ℤ) :
    (a-b)*(a-c)=a^2-a*(b+c)+b*c := by ring

def dust (x y : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => x * dust x y n + y * dust x y n

theorem dust_eval (n : ℕ) (x y : ℤ) : dust x y n = (x+y)^n := by
  induction n with
  | zero => simp [dust]
  | succ n ih =>
    rw [dust,ih,pow_succ]
    ring

theorem one_long (n : ℕ) : -dust (-2) 1 n=(-1:ℤ)^(n+1) := by
  rw [dust_eval,pow_succ]
  norm_num

theorem two_long (n : ℕ) :
    -dust (-2) 1 n+2*dust (-3) 2 n=(-1:ℤ)^(n+2) := by
  rw [dust_eval,dust_eval,pow_add]
  norm_num
  ring

theorem dust_subset {ι : Type} (s : Finset ι) (x y : ℤ) :
    ∑ a ∈ s.powerset, x^a.card*y^(s.card-a.card) = dust x y s.card := by
  classical
  rw [dust_eval, ← Finset.prod_const, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.prod_const,Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ha)]

theorem peeled_subset {ι : Type} (s : Finset ι) :
    -(∑ a ∈ s.powerset, (-2:ℤ)^a.card)+
      2*(∑ a ∈ s.powerset, (-3:ℤ)^a.card*2^(s.card-a.card))=(-1:ℤ)^(s.card+2) := by
  have h := dust_subset s (-2) 1
  simp only [one_pow,mul_one] at h
  rw [h,dust_subset,two_long]

theorem peel_choice {u v : ℚ} (h : BoxRegion u v) :
    ∃ s g : ℚ, 1-u-v<s ∧ s<(1+v-u)/4 ∧ 3*s<1-u ∧
      s<(u+v)/3 ∧ 0<g ∧ g<s ∧ 6*g<u+13*v-6 := by
  obtain ⟨_,a,b,c⟩ := peeling_room h
  have hw := h.1.2.2.2
  have hv := h.1.2.1
  have hg := h.2
  let l := min ((1+v-u)/4) (min ((1-u)/3) ((u+v)/3))
  have hl : 1-u-v<l := lt_min b (lt_min (by linarith) c)
  have hs : (1-u-v+l)/2 < l := by linarith
  obtain ⟨i,j,k⟩ := lt_min_iff.mp hs |>.imp_right lt_min_iff.mp
  let s := (1-u-v+l)/2
  have hp : 0<s := by unfold s; linarith
  have hpos : 0<min s ((u+13*v-6)/6) := lt_min hp (by linarith)
  have hlt := lt_min_iff.mp (show min s ((u+13*v-6)/6)/2 <
    min s ((u+13*v-6)/6) by linarith)
  exact ⟨s,min s ((u+13*v-6)/6)/2,by unfold s; linarith,i,by unfold s; linarith,
    k,by linarith,hlt.1,by linarith [hlt.2]⟩

end ExactOddAsymptotic.UniversalBreach
