module
public import LorentzianMatroidExpansion.WalkForms

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {α : Type*} [Fintype α]

namespace Graph
variable (G : Graph α)

/-- A local decomposition is supplied by any balanced triangle measure.
The degree identity fixes the link mass on each oriented edge. -/
structure Links (G : Graph α) where
  atVertex : α → Graph α
  degree : ∀ x y, (atVertex x).deg y = G.w x y
  marginal : ∀ y z, ∑ x, (atVertex x).w y z = G.w y z

theorem garland (L : G.Links) (f g : α → ℝ) :
    (∑ x, (L.atVertex x).cross f g) = G.cross f g := by
  unfold cross
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp only [← sum_mul, L.marginal]

theorem garland_norm (L : G.Links) (f g : α → ℝ) :
    (∑ x, (L.atVertex x).inner f g) = G.inner f g := by
  unfold inner
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [L.degree]
  simp only [G.symm y, deg, sum_mul]

theorem garland_mean (L : G.Links) (f : α → ℝ) (x : α) :
    (L.atVertex x).total f ^ 2 / (L.atVertex x).mass =
      G.deg x * G.step f x * G.step f x := by
  have k : (L.atVertex x).total f = G.deg x * G.step f x := by
    simp only [total, L.degree, G.step_mul]
  have m : (L.atVertex x).mass = G.deg x := by simp only [mass, L.degree]; rfl
  rw [k, m]
  by_cases h : G.deg x = 0
  · simp [h]
  field_simp

theorem localized (L : G.Links) {a : ℝ}
    (hl : ∀ x, (L.atVertex x).Spectral a) (f : α → ℝ) :
    G.cross f f ≤ a * G.inner f f + (1-a) * G.inner (G.step f) (G.step f) := by
  have h := sum_le_sum (s := univ) (fun x _ => hl x f)
  simp only [sum_add_distrib, G.garland L, G.garland_mean L, ← mul_sum, G.garland_norm L] at h
  exact h

theorem squared_diff (g : α → ℝ) :
    G.inner (fun x => g x - G.step g x) (fun x => g x - G.step g x) =
      G.inner g g - 2 * G.cross g g + G.inner (G.step g) (G.step g) := by
  rw [← G.inner_step]
  simp only [inner, mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem energy_test (f g : α → ℝ) (q : ℝ) :
    2*q*G.energy f g - q^2*G.energy g g ≤ G.energy f f := by
  have he := G.energy_nn (fun x => f x - q*g x)
  have h :
      G.energy (fun x => f x - q*g x) (fun x => f x - q*g x) =
      G.energy f f - q * G.energy f g - q * G.energy g f + q^2 * G.energy g g := by
    have hi : G.inner (fun x => f x - q*g x) (fun x => f x - q*g x) =
        G.inner f f - q * G.inner f g - q * G.inner g f + q^2 * G.inner g g := by
      simp only [inner, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hj : G.cross (fun x => f x - q*g x) (fun x => f x - q*g x) =
        G.cross f f - q * G.cross f g - q * G.cross g f + q^2 * G.cross g g := by
      simp only [cross, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [energy, hi, hj]
    ring
  rw [h, G.energy_symm g f] at he
  linarith

theorem unshift {f g : α → ℝ} (_ht : 0 < G.mass) (hg : G.shifted g = f) :
    G.energy f g = G.inner f f - G.total f ^ 2 / G.mass ∧
    G.inner (fun x => g x - G.step g x) (fun x => g x - G.step g x) = G.energy f g := by
  have hm := G.shifted_total g
  rw [hg] at hm
  have h (x : α) : g x - G.step g x = f x - G.total g := by
    have hh : g x - G.step g x + G.total g = f x := congrFun hg x
    linarith
  have k : G.energy f g = G.inner f f - G.total f * G.total g := by
    rw [G.energy_diff]
    simp only [inner, h, mul_sub, sum_sub_distrib, total, sum_mul]
  constructor
  · rw [k, hm]
    field_simp
  rw [k]
  have t : G.inner (fun x => g x - G.step g x) (fun x => g x - G.step g x) =
      G.inner f f - 2 * G.total f * G.total g + G.mass * G.total g ^ 2 := by
    simp only [h]
    generalize G.total g = t
    simp only [inner, total, mass, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [t, hm]
  ring

/-- Invert the shifted Laplacian on the full finite function space.
This avoids an eigenbasis and also works with zero-degree vertices. -/
theorem trickle (L : G.Links) (hc : G.Connected) {a : ℝ} (ha : a < 1/2)
    (hl : ∀ x, (L.atVertex x).Spectral a) :
    G.Spectral (a/(1-a)) := by
  intro f
  rcases G.mass_nn.eq_or_lt with ht | ht
  · have hd := (sum_eq_zero_iff_of_nonneg (fun x _ => G.deg_nn x)).mp ht.symm
    have h (x : α) := hd x (mem_univ _)
    have hw (x y : α) := G.row_zero (h x) y
    simp [cross, inner, total, hw, h]
  obtain ⟨g, hg⟩ := G.shifted_surj ht hc f
  obtain ⟨he, hf⟩ := G.unshift ht hg
  rw [G.squared_diff] at hf
  let q := 1 - a/(1-a)
  have hd : 0 < 1-a := by linarith
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  have hh : q * G.energy g g ≤ G.energy f g := by
    apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc, show (1-a)*q = 1-2*a by unfold q; field_simp; ring]
    rw [← hf, energy]
    linarith only [G.localized L hl g]
  have hs := G.energy_test f g q
  have hv : q * G.energy f g ≤ G.energy f f := by
    linarith only [hs, mul_le_mul_of_nonneg_left hh hq.le]
  rw [he, energy] at hv
  unfold q at hv
  linarith only [hv]

end Graph
end LorentzianMatroidExpansion.Walk
