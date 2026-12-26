import TwistCompatibility.Elliptic.Padic.Good

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

variable {h k x y : ℚ_[p]} {a b c : Class}

theorem parity_same (e : ‖x‖ = ‖y‖) : (cl x).1 = (cl y).1 := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,eq_comm,norm_eq_zero] at e
    rw [hx,e]
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (e ▸ norm_ne_zero_iff.mpr hx)
  have ht : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy,
    (zpow_right_strictMono₀ ht).injective.eq_iff,neg_inj] at e
  simp only [cl,e]

theorem depth_one (e : ‖x‖ = ‖(p : ℚ_[p])‖) : (cl x).1 = 1 := by
  rw [parity_same e,cl_prime]

theorem depth_gap (hx : x ≠ 0) (he : ‖x‖ < 1) (hv : (cl x).1 = 0) :
    ‖x‖ < ‖(p : ℚ_[p])‖ := by
  have ht : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hi := (Padic.norm_le_one_iff_val_nonneg x).mp he.le
  have hn : x.valuation ≠ 0 := by
    intro h
    rw [Padic.norm_eq_zpow_neg_valuation hx,h,neg_zero,zpow_zero] at he
    exact lt_irrefl _ he
  change (x.valuation : 𝔽) = 0 at hv
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x.valuation 2).mp hv
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation prime_ne,
    Padic.valuation_p,zpow_lt_zpow_iff_right₀ ht]
  omega

/-- A pair with nontrivial product is either close to a root or on the
common sphere. In the last case both valuation bits are the depth bit. -/
theorem pair_depth (hp : p ≠ 2)
    (h0 : h ≠ 0) (u : x ≠ 0 → a = cl x) (v : x ≠ h → b = cl (x-h)) (hn : a ≠ b) :
    a = cl h ∨ b = cl (-h) ∨ (a.1 = (cl h).1 ∧ b.1 = (cl h).1) := by
  rcases lt_trichotomy ‖x‖ ‖h‖ with hx|hx|hx
  · exact Or.inr (Or.inl ((v (ne_norm hx)).trans (small_left hp hx)))
  · by_cases hz : x = 0
    · subst x
      have he := norm_eq_zero.mp (hx.symm.trans norm_zero)
      exact (h0 he).elim
    by_cases t : ‖x-h‖ < ‖h‖
    · left
      have he := dominates hp (x := h) (y := h-x) (by rwa [norm_sub_rev])
      rw [sub_sub_cancel] at he
      exact (u hz).trans he
    have he : ‖x-h‖ = ‖h‖ :=
      le_antisymm ((norm_sub_le x h).trans (max_le hx.le le_rfl)) (not_lt.mp t)
    have hu : x ≠ h := by
      intro r
      rw [r,sub_self,norm_zero] at he
      exact hz (r.trans (norm_eq_zero.mp he.symm))
    exact Or.inr (Or.inr ⟨by rw [u hz,parity_same hx],by rw [v hu,parity_same he]⟩)
  · have hu := norm_pos_iff.mp ((norm_nonneg h).trans_lt hx)
    exact (hn (by rw [u hu,v (ne_norm hx).symm,dominates hp hx])).elim

structure Cluster (h k : ℚ_[p]) : Prop extends Distinct h k where
  size : ‖h‖ ≤ ‖k‖
  diff : ‖h-k‖ = ‖k‖

theorem Cluster.near (s : Cluster h k) (hp : p ≠ 2) (m : At h k x a b c)
    (hx : ‖x-k‖ < ‖k‖) : a = cl k ∧ b = cl (k-h) := by
  have hu := dominates hp (x := k) (y := k-x) (by rwa [norm_sub_rev])
  have hv := dominates hp (x := k-h) (y := k-x) (by
    rw [norm_sub_rev k x,norm_sub_rev k h,s.diff]; exact hx)
  rw [sub_sub_cancel] at hu
  rw [show k-h-(k-x) = x-h by ring] at hv
  have u : x ≠ 0 := by rintro rfl; simp at hx
  have v : x ≠ h := by rintro rfl; rw [s.diff] at hx; exact lt_irrefl _ hx
  exact ⟨(m.2.1 u).trans hu,(m.2.2.1 v).trans hv⟩

end TwistCompatibility.Elliptic.Odd
