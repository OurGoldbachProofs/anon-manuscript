module
public import QuarticAndSexticTwistsMordell.QstSexticVal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

def sCurve (k : ℤ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, k⟩

lemma sEquation {k : ℤ} {x y : ℚ} (h : (sCurve k).Nonsingular x y) :
    y ^ 2 = x ^ 3 + (k : ℚ) := by
  simpa [equation_iff, sCurve] using h.1

lemma sNonsingular {k : ℤ} (hk : k ≠ 0) {x y : ℚ}
    (h : y ^ 2 = x ^ 3 + (k : ℚ)) : (sCurve k).Nonsingular x y := by
  rw [nonsingular_iff]
  constructor
  · simpa [equation_iff, sCurve] using h
  · by_cases hx : x = 0
    · right
      have hy : y ≠ 0 := by
        intro he
        simp [he, hx, eq_comm, hk] at h
      simp [sCurve]
      exact fun he => hy (by linarith)
    · left
      simpa [sCurve, eq_comm] using (mul_ne_zero (show (3 : ℚ) ≠ 0 by norm_num) (pow_ne_zero 2 hx))

lemma sDouble {k : ℤ} {x y : ℚ} (h : (sCurve k).Nonsingular x y) (hy : y ≠ 0) :
    ∃ u v : ℚ, ∃ h' : (sCurve k).Nonsingular u v,
      Point.some x y h + Point.some x y h = Point.some u v h' ∧
      u = x * (x ^ 3 - 8 * k) / (4 * (x ^ 3 + k)) := by
  have ht : y ≠ (sCurve k).negY x y := by
    simp [negY, sCurve]
    exact fun h' => hy (by linarith)
  refine ⟨_, _, _, Point.add_self_of_Y_ne ht, ?_⟩
  rw [addX_self_of_Y_ne h.1 ht]
  simp only [sCurve, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₈]
  ring

lemma sFiniteOrbit {G : Type} [AddCommGroup G] (f : G → ℚ)
    (h : ∀ P, sRegular (f P) → f (P + P) = sStep (f P))
    {P : G} (ht : IsOfFinAddOrder P) : ¬sRegular (f P) := by
  classical
  intro hp
  obtain ⟨n, hn, hP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have reduce (j : ℕ) : (j % n) • P = j • P := by
    calc
      _ = (j % n + n * (j / n)) • P := by rw [add_nsmul, mul_nsmul, hP, smul_zero, add_zero]
      _ = _ := by rw [Nat.mod_add_div]
  let S := (Finset.range n).filter fun j => sRegular (f (j • P))
  have hS : S.Nonempty := by
    refine ⟨1 % n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩⟩
    rwa [reduce, one_smul]
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image S (fun j => sEscape (f (j • P))) hS
  have hr := (Finset.mem_filter.mp hj).2
  have hd := sEscape_step hr
  rw [← h _ hr, ← add_nsmul] at hd
  have hc := hm ((j + j) % n) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn),
    by rw [reduce]; exact hd.1⟩)
  rw [reduce] at hc
  exact hd.2.not_ge hc

def sAbscissa {k : ℤ} : (sCurve k).Point → ℚ
  | .zero => 0
  | .some x _ _ => x ^ 3 / (4 * k)

lemma sAbscissa_step {k : ℤ} (hk : k ≠ 0) (P : (sCurve k).Point)
    (hr : sRegular (sAbscissa P)) : sAbscissa (P + P) = sStep (sAbscissa P) := by
  cases P with
  | zero => exact (hr.1 rfl).elim
  | some x y h =>
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hz : 4 * (x ^ 3 / (4 * k)) + 1 ≠ (0 : ℚ) := hr.2.2.1
    have hxy : x ^ 3 + (k : ℚ) ≠ 0 := by
      intro he
      apply hz
      field_simp
      linarith
    have hy : y ≠ 0 := by
      intro he
      apply hxy
      rw [← sEquation h, he, zero_pow (by decide)]
    obtain ⟨u, v, hv, hd, hu⟩ := sDouble h hy
    rw [hd, sAbscissa, hu, sAbscissa, sStep]
    have h₁ : x ^ 3 / (4 * (k : ℚ)) - 2 = (x ^ 3 - 8 * (k : ℚ)) / (4 * (k : ℚ)) := by
      field_simp
      ring
    have h₂ : 4 * (x ^ 3 / (4 * (k : ℚ))) + 1 = (x ^ 3 + (k : ℚ)) / (k : ℚ) := by
      field_simp
    rw [h₁, h₂]
    field_simp

lemma sOrderTwo {k : ℤ} {x y : ℚ} (h : (sCurve k).Nonsingular x y) (hy : y = 0) :
    2 • Point.some x y h = 0 := by
  rw [two_nsmul]
  exact Point.add_self_of_Y_eq (by simp [negY, sCurve, hy])

lemma sOrderThree {k : ℤ} {x y : ℚ} (h : (sCurve k).Nonsingular x y) (hy : y ≠ 0)
    (hx : x = 0 ∨ x ^ 3 = -4 * (k : ℚ)) :
    3 • Point.some x y h = 0 := by
  obtain ⟨u, v, hv, hd, hu⟩ := sDouble h hy
  have heq : u = x := by
    have hn : x ^ 3 + (k : ℚ) ≠ 0 := by rw [← sEquation h]; exact pow_ne_zero _ hy
    rw [hu, div_eq_iff (mul_ne_zero (by norm_num) hn)]
    rcases hx with hx | hx <;> rw [hx] <;> ring
  have he := (Point.X_eq_iff (h₁ := hv) (h₂ := h)).mp heq
  rw [← hd] at he
  rcases he with he | he
  · exact (Point.some_ne_zero h (add_left_cancel (he.trans (add_zero _).symm))).elim
  · rw [show 3 = 2 + 1 by rfl, add_nsmul, two_nsmul, one_smul, he, neg_add_cancel]

lemma sOrderSix {k : ℤ} {x y : ℚ} (h : (sCurve k).Nonsingular x y)
    (hy : y ≠ 0) (hx : x ^ 3 = 8 * (k : ℚ)) : 6 • Point.some x y h = 0 := by
  obtain ⟨u, v, hv, hd, hu⟩ := sDouble h hy
  have hu0 : u = 0 := by simp [hu, hx]
  have hv0 : v ≠ 0 := by
    intro hv0
    have he := sEquation hv
    rw [hv0, hu0] at he
    apply hy
    have hh := sEquation h
    rw [hx] at hh
    nlinarith
  rw [show 6 = 2 * 3 by rfl, mul_nsmul, two_nsmul, hd]
  exact sOrderThree hv hv0 (.inl hu0)

theorem sTorsion_iff {k : ℤ} (hk : k ≠ 0) {x y : ℚ} (h : (sCurve k).Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔
      y = 0 ∨ x = 0 ∨ x ^ 3 = -4 * (k : ℚ) ∨ x ^ 3 = 8 * (k : ℚ) := by
  constructor
  · intro ht
    by_contra! he
    obtain ⟨hy, hx, ha, hb⟩ := he
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    apply sFiniteOrbit sAbscissa (sAbscissa_step hk) ht
    rw [sAbscissa]
    refine ⟨div_ne_zero (pow_ne_zero _ hx) (mul_ne_zero (by norm_num) hk'), ?_, ?_, ?_⟩
    · intro hh
      apply hb
      field_simp at hh
      linarith
    · intro hh
      apply pow_ne_zero 2 hy
      rw [sEquation h]
      field_simp at hh
      linarith
    · intro hh
      apply ha
      field_simp at hh
      linarith
  · intro he
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    by_cases hy : y = 0
    · exact ⟨2, by decide, sOrderTwo h hy⟩
    rcases he with he | he | he | he
    · contradiction
    · exact ⟨3, by decide, sOrderThree h hy (.inl he)⟩
    · exact ⟨3, by decide, sOrderThree h hy (.inr he)⟩
    · exact ⟨6, by decide, sOrderSix h hy he⟩

end QuarticAndSexticTwistsMordell

