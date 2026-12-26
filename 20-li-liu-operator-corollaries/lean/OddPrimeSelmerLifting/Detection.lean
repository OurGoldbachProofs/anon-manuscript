import Mathlib.Algebra.Group.Conj
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

variable {G A K : Type} [Group G] [CommGroup A] [Field K]
variable {π : G →* A} {t : A} {c d : G → K} {n m : ℕ}

/-- If a side is active and has a nonzero old class, c represents one
such class. The character is trivial on the selected fibre only. -/
def Test (π : G →* A) (t : A) (n : ℕ) (c : G → K) : Prop :=
  n ≠ 0 → ∃ χ : G →* K, (∃ w, χ w ≠ 1) ∧ (∀ g, π g = t → χ g = 1) ∧
    (∀ g h, c (g*h) = c g + χ g * c h) ∧
    ¬ ∃ z, ∀ g, c g = (χ g - 1) * z

def Hit (n : ℕ) (c : G → K) (g : G) : Prop := n ≠ 0 → c g ≠ 0

/-- Vanishing on the kernel of an abelian quotient would force a coboundary. -/
theorem variation (h : Test π t n c) (hn : n ≠ 0) :
    ∃ w, π w = 1 ∧ c w ≠ 0 := by
  obtain ⟨χ, ⟨w,hw⟩, _, add, nc⟩ := h hn
  by_contra! hf
  have desc (g k : G) (e : π g = π k) : c g = c k := by
    have h₁ := hf (k⁻¹*g) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    simpa [h₁] using add k (k⁻¹*g)
  apply nc
  refine ⟨c w / (χ w - 1), fun g => ?_⟩
  have eq := desc (w*g) (g*w) (by rw [map_mul, map_mul, mul_comm])
  rw [add, add] at eq
  rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr hw)]
  linear_combination eq

theorem hit_conjugate {g k : G} (h : Test π t n c)
    (hg : π g = t) (hc : Hit n c g) (e : IsConj g k) : Hit n c k := by
  intro hn hz
  obtain ⟨χ, _, fiber, add, _⟩ := h hn
  have hk := (isConj_iff_eq.mp (π.map_isConj e)).symm.trans hg
  obtain ⟨u, hu⟩ := e
  have eq := congrArg c hu.eq
  rw [add, add, fiber k hk, hz, zero_add, one_mul] at eq
  exact mul_ne_zero ((Group.isUnit (u : G)).map χ).ne_zero (hc hn)
    (add_left_cancel (eq.trans (add_zero _).symm))

theorem hit_one (h : Test π t n c) {g : G} (hg : π g = t) :
    ∃ k, π k = t ∧ Hit n c k := by
  by_cases ok : Hit n c g
  · exact ⟨g,hg,ok⟩
  unfold Hit at ok
  push Not at ok
  obtain ⟨hn, hz⟩ := ok
  obtain ⟨w, hw, hne⟩ := variation h hn
  obtain ⟨χ, _, fiber, add, _⟩ := h hn
  refine ⟨g*w, by rw [map_mul, hw, mul_one, hg], fun _ => ?_⟩
  rwa [add, hz, fiber g hg, one_mul, zero_add]

/-- Two affine zero sets cannot cover this fibre in odd characteristic.
No independence assumption between the two tests is required. -/
theorem hit_both (odd : (2 : K) ≠ 0) (a : Test π t n c) (b : Test π t m d)
    (avail : ∃ g, π g = t) :
    ∃ g, π g = t ∧ ∀ k, IsConj g k → π k = t ∧ Hit n c k ∧ Hit m d k := by
  suffices ∃ g, π g = t ∧ Hit n c g ∧ Hit m d g by
    obtain ⟨g,hg,hc,hd⟩ := this
    exact ⟨g,hg,fun _ e => ⟨(isConj_iff_eq.mp (π.map_isConj e)).symm.trans hg,
      hit_conjugate a hg hc e, hit_conjugate b hg hd e⟩⟩
  obtain ⟨g₀,h₀⟩ := avail
  obtain ⟨g,hg,hc⟩ := hit_one a h₀
  by_cases ok : Hit m d g
  · exact ⟨g,hg,hc,ok⟩
  unfold Hit at ok
  push Not at ok
  obtain ⟨hm, hz⟩ := ok
  obtain ⟨w, hw, hne⟩ := variation b hm
  obtain ⟨χ, _, fiber, add, _⟩ := b hm
  have he : π (g*w) = t := by rw [map_mul, hw, mul_one, hg]
  have hd : d (g*w) = d w := by rw [add, hz, fiber g hg, one_mul, zero_add]
  by_cases h : Hit n c (g*w)
  · exact ⟨g*w,he,h,fun _ => hd ▸ hne⟩
  unfold Hit at h
  push Not at h
  obtain ⟨hn,hz'⟩ := h
  obtain ⟨ψ, _, f, add', _⟩ := a hn
  refine ⟨g*w*w, by rw [map_mul, hw, mul_one, he], fun _ => ?_, fun _ => ?_⟩
  · rw [add', hz', f _ he, one_mul, zero_add]
    intro hcw
    rw [add', hcw, mul_zero, add_zero] at hz'
    exact hc hn hz'
  · rw [add, hd, fiber _ he, one_mul, ← two_mul]
    exact mul_ne_zero odd hne

end OddPrimeSelmerLifting
