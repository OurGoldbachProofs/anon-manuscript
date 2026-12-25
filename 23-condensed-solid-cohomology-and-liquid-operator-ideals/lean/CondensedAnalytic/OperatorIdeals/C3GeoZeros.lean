import CondensedAnalytic.OperatorIdeals.C3GeoCount

/-! Nondegenerate odd-dimensional forms over prime fields. All isotropic
counts here include the origin. -/

noncomputable section
open Module Finset
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.C3

lemma char_ne_two {p : ℕ} (hp : 3 ≤ p) : (2:ZMod p) ≠ 0 := by
  rw [show (2:ZMod p) = ((2:ℕ):ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

open Quad
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] {B : LinearMap.BilinForm (ZMod p) E}

theorem odd_zeros (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    {m : ℕ} (hd : finrank (ZMod p) E = 2*m+1) :
    (univ.filter (fun x => B x x = 0)).card = p^(2*m) := by
  induction m generalizing E with
  | zero =>
    rw [mul_zero,pow_zero]
    apply Quad.singleton_zero
    rintro ⟨e,he,h₀⟩
    obtain ⟨f,hf⟩ := partner hb he
    have hh := plane_dimension hs h₀ hf
    omega
  | succ m ih =>
    obtain ⟨e,he,h₀⟩ := initial_zero (p := p) (by omega) B (by omega)
    obtain ⟨f,hf⟩ := partner hb he
    have hh := plane_dimension hs h₀ hf
    have ht : finrank (ZMod p) (plane B e f) = 2*m+1 := by omega
    have hc := ih (hs.restrict _) (plane_nondegenerate hs hb h₀ hf) ht
    rw [count_recurrence (char_ne_two hp) hs h₀ hf,hc,
      Module.card_eq_pow_finrank (K := ZMod p) (V := plane B e f),ZMod.card,ht]
    rw [show 2*(m+1) = (2*m+1)+1 by omega,pow_succ _ (2*m+1)]
    rw [mul_comm p,← pow_succ,← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p),mul_comm]

theorem binary_zeros (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 2) :
    let z := (univ.filter (fun x => B x x = 0)).card
    z = 1 ∨ z = p-1+p := by
  by_cases h : ∃ x : E, x ≠ 0 ∧ B x x = 0
  · right
    obtain ⟨e,he,h₀⟩ := h
    obtain ⟨f,hf⟩ := partner hb he
    have hh := plane_dimension hs h₀ hf
    have ht : finrank (ZMod p) (plane B e f) = 0 := by omega
    have hc : Fintype.card (plane B e f) = 1 := by
      rw [Module.card_eq_pow_finrank (K := ZMod p),ht,pow_zero]
    have hu : (univ.filter (fun x => B.restrict (plane B e f) x x = 0)).card = 1 := by
      apply Quad.singleton_zero
      rintro ⟨x,hx,_⟩
      exact hx (Fintype.card_le_one_iff.mp hc.le x 0)
    rw [count_recurrence (char_ne_two hp) hs h₀ hf,hc,hu,ZMod.card,mul_one,mul_one]
  exact Or.inl (Quad.singleton_zero h)

theorem four_zeros (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 4) :
    Nat.dist (univ.filter (fun x => B x x = 0)).card (p^3) ≤ p*(p-1) := by
  obtain ⟨e,he,h₀⟩ := initial_zero (p := p) (by omega) B (by omega)
  obtain ⟨f,hf⟩ := partner hb he
  have hh := plane_dimension hs h₀ hf
  have ht : finrank (ZMod p) (plane B e f) = 2 := by omega
  rw [count_recurrence (char_ne_two hp) hs h₀ hf,
    Module.card_eq_pow_finrank (K := ZMod p) (V := plane B e f),ZMod.card,ht]
  have h₁ : (p-1)*p^2+p+p*(p-1) = p^3 := by
    have he : p-1 + 1 = p := by omega
    calc
      _ = p^2*(p-1) + p*(p-1 + 1) := by ring
      _ = p^2*(p-1) + p^2 := by rw [he, sq]
      _ = p^3 := by rw [← Nat.mul_succ,Nat.succ_eq_add_one, he, pow_succ _ 2]
  have h₂ : (p-1)*p^2 + p*(p-1+p) = p^3 + p*(p-1) := by
    have he : p-1 + 1 = p := by omega
    calc
      _ = p^2*(p-1 + 1) + p*(p-1) := by ring
      _ = _ := by rw [he,pow_succ _ 2]
  rcases binary_zeros hp (hs.restrict _) (plane_nondegenerate hs hb h₀ hf) ht with h|h
  · rw [h,mul_one,Nat.dist]
    omega
  · rw [h,h₂,Nat.dist]
    omega

theorem tangent_zeros (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    {m : ℕ} (hd : finrank (ZMod p) E = 2*m+3) {u : E} (hu : u ≠ 0) (h₀ : B u u = 0) :
    (univ.filter (fun x => B x x = 0 ∧ B u x = 0)).card = p^(2*m+1) := by
  obtain ⟨f,hf⟩ := partner hb hu
  have hh := plane_dimension hs h₀ hf
  have ht : finrank (ZMod p) (plane B u f) = 2*m+1 := by omega
  rw [tangent_count hs h₀ hf,odd_zeros hp (hs.restrict _)
    (plane_nondegenerate hs hb h₀ hf) ht,ZMod.card,pow_succ']

theorem hyperplane_zeros (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 5) {u : E} (hu : u ≠ 0) :
    Nat.dist (univ.filter (fun x => B x x = 0 ∧ B u x = 0)).card (p^3) ≤ p*(p-1) := by
  by_cases h : B u u = 0
  · rw [tangent_zeros (m := 1) hp hs hb hd hu h]
    simp [Nat.dist]
  have hd' : finrank (ZMod p) (B.orthogonal (ZMod p ∙ u)) = 4 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hb,hd,finrank_span_singleton hu]
  rw [ortho_count]
  exact four_zeros hp (hs.restrict _) (B.restrict_nondegenerate_orthogonal_spanSingleton
    hb hs.isRefl h) hd'

end CondensedAnalytic.OperatorIdeals.C3
