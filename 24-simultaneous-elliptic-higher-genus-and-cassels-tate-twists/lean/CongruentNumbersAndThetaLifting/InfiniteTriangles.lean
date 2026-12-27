module
public import CongruentNumbersAndThetaLifting.TriangleCatalogue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

open scoped Nat

theorem strip_square {g n r : ℕ} (h : (g^2*n)%8 = r) (hr : r=1 ∨ r=2 ∨ r=3) :
    n%8=r := by
  rw [Nat.mul_mod,Nat.pow_mod] at h
  have hg : g%8=0 ∨ g%8=1 ∨ g%8=2 ∨ g%8=3 ∨ g%8=4 ∨ g%8=5 ∨ g%8=6 ∨ g%8=7 := by omega
  rcases hg with e|e|e|e|e|e|e|e <;> rw [e] at h <;> norm_num at h <;> omega

theorem new_factor {p a b g n : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (h : g^2*n = p*a*b) : p ∣ n := by
  have hpn : p ∣ g^2*n := by rw [h,mul_assoc]; exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp hpn with e|e
  · obtain ⟨v,hv⟩ := hp.dvd_of_dvd_pow e
    have he : a*b = p*(v^2*n) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc,← h,hv]; ring
    exact ((hp.dvd_mul.mp (show p ∣ a*b from ⟨_,he⟩)).elim ha hb).elim
  · exact e

/-- Write the fixed smaller parameter as l times a square. -/
theorem unbounded_family (a k l d r : ℕ) (hk : 0 < k) (ha : k < a)
    (hl : 0 < l) (hd : 0 < d) (ek : k=l*d^2)
    (er : (a*l*(a^2-k^2))%8=r) (hr : r=1 ∨ r=2 ∨ r=3) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Squarefree n ∧ n%8=r ∧ Congruent n := by
  obtain ⟨p,hp,hgt,hmod⟩ := Nat.exists_prime_gt_modEq_one (N+a+k+l) (by decide : 8 ≠ 0)
  let m := p*a
  have hm : a ≤ m := Nat.le_mul_of_pos_left a hp.pos
  have hkm : k^2 < m^2 := by nlinarith
  have hka : k^2 ≤ a^2 := by nlinarith
  have hma : m ≡ a [MOD 8] := by simpa [m] using hmod.mul_right a
  have hsub := Nat.ModEq.sub hkm.le hka (hma.pow 2) (Nat.ModEq.refl (k^2))
  obtain ⟨g,n,hg,hs⟩ := exists_sq_mul_squarefree (m*l*(m^2-k^2))
  have hres : (g^2*n)%8 = r := by
    rw [hg,← er]
    exact (hma.mul_right l).mul hsub
  have hpnd : ¬ p ∣ m^2-k^2 := by
    intro e
    have hp2 : p ∣ m^2 := dvd_pow (show p ∣ m from dvd_mul_right _ _) (by decide)
    have hpk := hp.dvd_of_dvd_pow ((Nat.dvd_sub_iff_right hkm.le hp2).mp e)
    have := Nat.le_of_dvd hk hpk
    omega
  have hpal : ¬ p ∣ a*l := by
    intro e
    rcases hp.dvd_mul.mp e with e|e
    · have := Nat.le_of_dvd (show 0 < a by omega) e; omega
    · have := Nat.le_of_dvd hl e; omega
  have hpn : p ∣ n := new_factor hp hpal hpnd (g:=g) (by rw [hg]; unfold m; ring)
  have hn := Nat.pos_of_ne_zero hs.ne_zero
  have hg0 : 0 < g := by
    have ez : 0 < g^2*n := by
      rw [hg]
      exact mul_pos (mul_pos (by omega) hl) (Nat.sub_pos_of_lt hkm)
    by_contra! eh
    rw [show g = 0 by omega] at ez
    norm_num at ez
  refine ⟨n,lt_of_lt_of_le (by omega : N < p) (Nat.le_of_dvd hn hpn),hs,strip_square hres hr,?_⟩
  apply euclid_witness n m k (g*d) (by positivity) hk (by omega)
  have he : n*(g*d)^2 = m*k*(m^2-k^2) := by
    calc
      _ = g^2*n*d^2 := by ring
      _ = _ := by rw [hg,ek]; ring
  rw [he, ← mul_add,Nat.sub_add_cancel hkm.le]

theorem even_sign_unbounded {r : ℕ} (hr : r=1 ∨ r=2 ∨ r=3) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Squarefree n ∧ n%8=r ∧ Congruent n := by
  rcases hr with rfl|rfl|rfl
  · exact unbounded_family 25 16 1 4 1 (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by decide) N
  · exact unbounded_family 9 8 2 2 2 (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by decide) N
  · exact unbounded_family 73 48 3 4 3 (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by decide) N

#print axioms strip_square
#print axioms new_factor
#print axioms unbounded_family
#print axioms even_sign_unbounded

end CongruentNumbersAndThetaLifting
