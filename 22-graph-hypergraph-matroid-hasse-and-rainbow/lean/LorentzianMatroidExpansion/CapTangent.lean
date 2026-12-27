module
public import LorentzianMatroidExpansion.MixedForms

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Capacity

open Finset

variable {I : Type} [Fintype I] {p : Table I} {x y : Vec I}

/-- The diagonal contraction is the value multiplied by the degree factorial. -/
def diag (p : Table I) (d : ℕ) (x : Vec I) : ℝ :=
  mix p (List.replicate d x) 0

theorem diag_succ (p : Table I) (d : ℕ) (x : Vec I) :
    diag p (d+1) x = diag (deriv x p) d x := by
  unfold diag
  rw [List.replicate_succ, mix_cons, mix_deriv]

theorem diag_nonneg (hp : NN p) (d : ℕ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ diag p d x := by
  apply hp.mix _ 0
  intro v hv i
  rw [List.mem_replicate.mp hv |>.2]
  exact hx i

theorem change_direction (hp : NN p) (d : ℕ) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (he : 0 < diag p (d+1) x) :
    0 < diag (deriv y p) d x := by
  have hn : NN (mix p (List.replicate d x)) := by
    apply hp.mix
    intro v hv i
    rw [List.mem_replicate.mp hv |>.2]
    exact (hx i).le
  rw [diag_succ, diag, mix_deriv, deriv] at he
  rw [diag, mix_deriv, deriv]
  obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg
    (fun i _ => mul_nonneg (hx i).le (hn (i ::ₘ 0)))).mp he
  exact sum_pos' (fun i _ => mul_nonneg (hy i).le (hn _))
    ⟨i, mem_univ _, mul_pos (hy i) (pos_of_mul_pos_right hi (hx i).le)⟩

theorem double_mix (p : Table I) (x y z : Vec I) (d : ℕ) :
    diag (deriv y (deriv z p)) d x =
      form (hess (mix p (List.replicate d x)) 0) z y := by
  rw [diag, mix_deriv, mix_deriv]
  simp only [deriv, form, hess, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem adjacent {d : ℕ} (hp : NN p) (hg : Good (d+2) p)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    diag p (d+2) x * diag (deriv y (deriv y p)) d x ≤
      diag (deriv y p) (d+1) x ^ 2 := by
  have hh := hg (List.replicate d x) (by simp) (by
    intro v hv i
    rw [List.mem_replicate.mp hv |>.2]
    exact hx i)
  have hn := diag_nonneg ((hp.deriv hy).deriv hy) d hx
  rw [double_mix] at hn
  rw [diag_succ p, diag_succ (deriv x p), diag_succ (deriv y p),
    deriv_comm p x y, double_mix, double_mix, double_mix]
  exact hh.af x y hn

/-- The homogeneous first-order tangent bound, proved by successive mixed
Hessian inequalities. Only the base direction has to give positive value. -/
theorem tangent (d : ℕ) (hp : NN p) (hg : Good (d+1) p) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (he : 0 < diag p (d+1) x) :
    diag p (d+1) y * diag p (d+1) x ^ d ≤ diag (deriv y p) d x ^ (d+1) := by
  induction d generalizing p with
  | zero =>
    rw [diag_succ p 0 y, pow_zero, mul_one, pow_one]
    exact le_rfl
  | succ d ih =>
    have hn := hp.deriv (fun i => (hy i).le)
    have hm := change_direction hp (d+1) hx hy he
    have hrec := ih hn (hg.deriv fun i => (hy i).le) hm
    have hq := adjacent hp hg (fun i => (hx i).le) (fun i => (hy i).le)
    have hz := diag_nonneg (hn.deriv fun i => (hy i).le) d (fun i => (hx i).le)
    have hpow := pow_le_pow_left₀ (mul_nonneg he.le hz) hq (d+1)
    apply le_of_mul_le_mul_right _ (pow_pos hm d)
    rw [diag_succ p (d+1) y]
    calc
      _ = (diag (deriv y p) (d+1) y * diag (deriv y p) (d+1) x ^ d) *
          diag p (d+2) x ^ (d+1) := by ring
      _ ≤ diag (deriv y (deriv y p)) d x ^ (d+1) * diag p (d+2) x ^ (d+1) :=
        mul_le_mul_of_nonneg_right hrec (pow_pos he _).le
      _ = (diag p (d+2) x * diag (deriv y (deriv y p)) d x) ^ (d+1) := by
        rw [mul_pow, mul_comm]
      _ ≤ _ := by
        rw [← pow_add, show (d+1+1)+d = 2*(d+1) by omega, pow_mul]
        exact hpow

/-- Sharp one-variable loss. Vanishing slope contradicts a positive
capacity, and the degree-one endpoint needs no limiting argument. -/
theorem optimize (n : ℕ) (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → c * t * a ^ n ≤ (a + t*b) ^ (n+1)) :
    c * (n : ℝ)^n ≤ ((n : ℝ)+1)^(n+1) * b := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, pow_zero, mul_one, zero_add, pow_one, one_mul] at h ⊢
    by_contra! hlt
    let t := (a+1) / (c-b)
    have ht : 0 < t := div_pos (by linarith only [ha]) (sub_pos.mpr hlt)
    have h1 : t * (c-b) = a+1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
    linarith only [h t ht, h1]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hb' : 0 < b := by
    rcases hb.eq_or_lt with h0 | h0
    · subst b
      have hh := h ((a+1)/c) (div_pos (by linarith only [ha]) hc)
      rw [mul_div_cancel₀ _ hc.ne', mul_zero, add_zero, pow_succ] at hh
      linarith only [hh, pow_pos ha n]
    · exact h0
  have hh := h (a/(n*b)) (div_pos ha (mul_pos hp hb'))
  have he : a + a/(n*b)*b = ((n : ℝ)+1)*a/n := by field_simp
  rw [he, div_pow, mul_pow, pow_succ a, pow_succ (n : ℝ)] at hh
  field_simp at hh
  linarith only [hh]

end LorentzianMatroidExpansion.Capacity
