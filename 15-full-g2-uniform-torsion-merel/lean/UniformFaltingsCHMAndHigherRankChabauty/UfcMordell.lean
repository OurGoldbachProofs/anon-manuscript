import UniformFaltingsCHMAndHigherRankChabauty.UfcDenominator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

def Stage (e : ℤ) (s : ℚ) : Prop :=
  ∃ v : ℚ, v ^ 2 = s ^ 4 + 3 * (e : ℚ) * s ^ 2 + 3

theorem dualRoot {e : ℤ} {s : ℚ} (he : e ^ 2 = 1) (hs : Stage e s) :
    ∃ r : ℚ, r^4 = (4*s^2 + 6*(e : ℚ))*r^2 + 3 := by
  obtain ⟨v,hv⟩ := hs
  have he' : (e : ℚ)^2 = 1 := by exact_mod_cast he
  let t := 2*s^2 + 3*(e : ℚ)
  have hm : (t + 2*v)*(t - 2*v) = 3*((-1 : ℤ) : ℚ) := by
    unfold t
    push_cast
    linear_combination 9 * he' - 4 * hv
  have hz : (2*s)^2 = (t + 2*v) + (t - 2*v) + 3*((-2*e : ℤ) : ℚ) := by
    unfold t
    push_cast
    ring
  have h : t^2 - 4*v^2 = -3 := by push_cast at hm; linarith
  rcases squareMember (by simp) hm hz with ⟨r,hr⟩ | ⟨r,hr⟩
  all_goals
    refine ⟨r, ?_⟩
    rw [show 4*s^2 + 6*(e : ℚ) = 2*t by unfold t; ring, show r^4 = (r^2)^2 by ring, ← hr]
    linear_combination -h

theorem precursor {e : ℤ} {s : ℚ} (he : e ^ 2 = 1) (hs : Stage e s) :
    ∃ u r : ℚ, (u*r)^2 = u^4 + 3*(e : ℚ)*u^2 + 3 ∧ u^4 - 3 = 2*s*u^2*r := by
  obtain ⟨r,hr⟩ := dualRoot he hs
  have he' : (e : ℚ)^2 = 1 := by exact_mod_cast he
  let x := (r^2 - 3*(e : ℚ) + 2*s*r)/2
  let y := (r^2 - 3*(e : ℚ) - 2*s*r)/2
  have hm : x*y = 3*((1 : ℤ) : ℚ) := by
    unfold x y
    push_cast
    linear_combination hr / 4 + 9 * he' / 4
  have hz : r^2 = x+y+3*(e : ℚ) := by unfold x y; ring
  have hd : x-y = 2*s*r := by unfold x y; ring
  rcases squareMember (by simp) hm hz with ⟨u,hu⟩ | ⟨u,hu⟩
  · refine ⟨u,r, ?_, ?_⟩
    · push_cast at hm
      rw [mul_pow, hz, show u^4 = (u^2)^2 by ring, ← hu]
      linear_combination hm
    · push_cast at hm
      rw [show u^4 = (u^2)^2 by ring, ← hu]
      linear_combination hm + x * hd
  · refine ⟨u,-r, ?_, ?_⟩
    · push_cast at hm
      rw [mul_pow, neg_sq, hz, show u^4 = (u^2)^2 by ring, ← hu]
      linear_combination hm
    · push_cast at hm
      rw [show u^4 = (u^2)^2 by ring, ← hu]
      linear_combination hm - y * hd

theorem descent {e : ℤ} (he : e ^ 2 = 1) (s : ℚ) (hs : Stage e s) :
    s ^ 2 = 1 ∧ (e : ℚ) = -1 := by
  obtain ⟨u,r,hr,ht⟩ := precursor he hs
  have hu : u^2 = 1 ∧ (e : ℚ) = -1 := by
    rcases denominatorStep he hr ht with h | h
    · exact descent he u ⟨u*r,hr⟩
    · exact h
  rw [mul_pow, show u^4 = (u^2)^2 by ring, hu.1, hu.2] at hr
  rw [show u^4 = (u^2)^2 by ring, hu.1] at ht
  have h1 : r^2 = 1 := by linarith
  refine ⟨?_, hu.2⟩
  have h2 : s*r = -1 := by linarith
  have h3 := congrArg (fun z : ℚ => z^2) h2
  simpa [mul_pow,h1] using h3
termination_by s.den

theorem shiftClass {x y z : ℚ} {e : ℤ} (he : e^2 = 1) (hm : x*y = 3)
    (hz : z^2 = x+y+3*(e : ℚ)) : (x = 1 ∨ x = 3) ∧ (e : ℚ) = -1 := by
  have h1 : x*y = 3*((1 : ℤ) : ℚ) := by simpa
  rcases squareMember (by simp) h1 hz with ⟨s,hs⟩ | ⟨s,hs⟩
  · rw [hs] at hm hz
    have h := descent he s ⟨s*z, by rw [mul_pow,hz]; linear_combination hm⟩
    exact ⟨.inl (hs.trans h.1), h.2⟩
  · rw [hs] at hm hz
    have h := descent he s ⟨s*z, by rw [mul_pow,hz]; linear_combination hm⟩
    rw [h.1] at hm
    exact ⟨.inr (by linarith), h.2⟩

theorem mordellOne (x y : ℚ) :
    y^2 = x^3 + 1 ↔ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨
      (x = 2 ∧ (y = 3 ∨ y = -3)) := by
  constructor
  · intro h
    by_cases hn : x+1 = 0
    · exact .inl ⟨by linarith, by rw [show x = -1 by linarith] at h; nlinarith⟩
    have hz : (y/(x+1))^2 = (x+1) + 3/(x+1) + 3*((-1 : ℤ) : ℚ) := by
      push_cast
      field_simp
      linarith
    have hm : (x+1)*(3/(x+1)) = 3 := by field_simp
    rcases (shiftClass (by decide) hm hz).1 with h' | h'
    · right; left
      refine ⟨by linarith, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
      rw [h, show x = 0 by linarith]
      norm_num
    · right; right
      refine ⟨by linarith, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
      rw [h, show x = 2 by linarith]
      norm_num
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩) <;> norm_num

theorem mordellMinusOne (x y : ℚ) : y^2 = x^3 - 1 ↔ x = 1 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hn : x-1 = 0
    · exact ⟨by linarith, by rw [show x = 1 by linarith] at h; nlinarith⟩
    have hz : (y/(x-1))^2 = (x-1) + 3/(x-1) + 3*((1 : ℤ) : ℚ) := by
      push_cast
      field_simp
      linarith
    have hm : (x-1)*(3/(x-1)) = 3 := by field_simp
    have hh := (shiftClass (by decide) hm hz).2
    norm_num at hh
  · rintro ⟨rfl,rfl⟩
    norm_num

end Ufc
