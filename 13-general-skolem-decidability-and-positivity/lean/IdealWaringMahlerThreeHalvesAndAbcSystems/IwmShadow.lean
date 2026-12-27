module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmBackward

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem shadow {p q N : ℕ} {x t δ : ℝ} (hq : 0 < q) (hp : q < p) (hc : p.Coprime q)
    (hx : 0 < x) (hm : p*t + q*δ ≤ 1)
    (hs : ∀ i j, N ≤ i → N ≤ j → |frac p q x j - frac p q x i| < t)
    (n i j : ℕ) (hi : N ≤ i) (hj : N ≤ j)
    (h : |frac p q x (j+n) - frac p q x (i+n)| < δ) :
    |frac p q x j - frac p q x i| < δ ∧ q^n ∣ whole p q x j - whole p q x i := by
  induction n generalizing i j with
  | zero => exact ⟨h,by simp⟩
  | succ n ih =>
    rw [show j+n.succ = j+1+n by omega, show i+n.succ = i+1+n by omega] at h
    obtain ⟨hn,d⟩ := ih (i+1) (j+1) (by omega) (by omega) h
    obtain ⟨hl,eq⟩ := backwards hq hp hx hm (hs i j hi hj) hn
    refine ⟨hl,(hc.symm.pow_left _).dvd_of_dvd_mul_left ?_⟩
    rw [eq,pow_succ',Nat.mul_dvd_mul_iff_left hq]
    exact d

theorem block_obstruction {p q N B n : ℕ} {x t δ : ℝ} (hq : 0 < q) (hp : q < p)
    (hc : p.Coprime q) (hx : 0 < x) (hm : p*t + q*δ ≤ 1)
    (hs : ∀ i j, N ≤ i → N ≤ j → |frac p q x j - frac p q x i| < t)
    (hz : ∀ i j, N ≤ i → i < j → whole p q x i < whole p q x j)
    (hB : 0 < B) (hδ : 1 ≤ (B:ℝ)*δ) (hn : whole p q x (N+B) < q^n) : False := by
  obtain ⟨i,j,hij,hj,hclose⟩ := bins hB (fun i => frac p q x (N+i+n))
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
  have hd := (shadow hq hp hc hx hm hs n (N+i) (N+j) (by omega) (by omega)
    ((mul_lt_mul_iff_right₀ (by positivity : 0 < (B:ℝ))).mp (hclose.trans_le hδ))).2
  have he := hz (N+i) (N+j) (by omega) (by omega)
  have hl : whole p q x (N+j) ≤ whole p q x (N+B) := by
    rcases hj.eq_or_lt with rfl|h'
    · exact le_rfl
    · exact (hz _ _ (by omega) (by omega)).le
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt he) hd
  omega

end Iwm
