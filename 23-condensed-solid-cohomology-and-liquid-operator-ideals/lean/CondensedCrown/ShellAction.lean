import CondensedCrown.ShellSums

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

variable {q l b : ℕ} [Fact q.Prime] {U Y : Type}
    [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]
variable [Fintype (U →ₗ[ZMod q] Y)]

variable (hq : 3 ≤ q) (hu : finrank (ZMod q) U = l)
    (hy : finrank (ZMod q) Y = b) (hb : l ≤ b)

abbrev Mat {q : ℕ} [Fact q.Prime] (U Y : Type) [AddCommGroup U] [Module (ZMod q) U]
    [AddCommGroup Y] [Module (ZMod q) Y] :=
  Matrix (U →ₗ[ZMod q] Y) (U →ₗ[ZMod q] Y) ℝ

def table (f : (U →ₗ[ZMod q] Y) → ℝ) : Mat (q := q) U Y := of fun A B => f (A-B)

def W (b : ℕ) : Mat (q := q) U Y := table (valAt b)

omit [Fintype U] [Fintype Y] [Fintype (U →ₗ[ZMod q] Y)] in
lemma symm (b : ℕ) (A B : U →ₗ[ZMod q] Y) : valAt b (A-B) = valAt b (B-A) := by
  rw [← neg_sub B A,valAt,valAt,height,height,LinearMap.range_neg]

omit [Fintype U] [Fintype Y] [Fintype (U →ₗ[ZMod q] Y)] in
theorem transpose (b : ℕ) : (W (q := q) (U := U) (Y := Y) b)ᵀ = W b := by
  ext i j
  exact symm b j i

include hq hu hy hb

lemma radial (A : U →ₗ[ZMod q] Y) (f : (U →ₗ[ZMod q] Y) → ℝ)
    (hf : ∀ X Z : U →ₗ[ZMod q] Y, X.ker = Z.ker → f X = f Z) :
    ∑ B, valAt b (A+B) * f B = valAt b A * ∑ B, valAt b B * f B := by
  let d (B : U →ₗ[ZMod q] Y) := valAt b (A+B) - valAt b A * valAt b B
  have hz (S : Submodule (ZMod q) U) :
      (∑ B : U →ₗ[ZMod q] Y, if S ≤ B.ker then d B else 0) = 0 := by
    by_cases h : S = ⊤
    · refine sum_eq_zero fun B _ => ?_
      split
      next hh =>
        have ht : B = 0 := LinearMap.ker_eq_top.mp (top_unique (h ▸ hh))
        simp [ht,d,base]
      rfl
    have ha := proper_sum hq hu hy hb S h A
    have hh := proper_sum hq hu hy hb S h 0
    simp only [zero_add] at hh
    refine Eq.trans ?_ (show (∑ B : U →ₗ[ZMod q] Y, if S ≤ B.ker then valAt b (A+B) else 0) -
      valAt b A * (∑ B : U →ₗ[ZMod q] Y, if S ≤ B.ker then valAt b B else 0) = 0 by rw [ha,hh]; ring)
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun B _ => by by_cases he : S ≤ B.ker <;> simp [he,d]
  have hs (S : Submodule (ZMod q) U) :
      (∑ B : U →ₗ[ZMod q] Y, if B.ker = S then d B * f B else 0) = 0 := by
    by_cases h : ∃ B : U →ₗ[ZMod q] Y, B.ker = S
    · obtain ⟨X,rfl⟩ := h
      have hh := isolate LinearMap.ker d hz X.ker
      refine Eq.trans ?_ ((congrArg (· * f X) hh).trans (zero_mul _))
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.ker = X.ker
      · simp only [h,↓reduceIte,hf i X h]
      simp [h]
    push Not at h
    simp [h]
  have hh : ∑ B, d B * f B = 0 := by
    have hh := sum_eq_zero (s := univ) fun S _ => hs S
    rw [sum_comm] at hh
    simpa using hh
  simp only [d,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,sub_eq_zero] at hh
  exact hh

theorem action (f : (U →ₗ[ZMod q] Y) → ℝ)
    (hf : ∀ X Z : U →ₗ[ZMod q] Y, X.ker = Z.ker → f X = f Z) :
    W b * table f = (∑ B, valAt b B * f B) • W b := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  have he := Equiv.sum_comp (Equiv.addRight j) (fun k => W b i k * table f k j)
  rw [← he]
  change (∑ k, valAt b (i-(k+j)) * f (k+j-j)) = valAt b (i-j) * _
  simp_rw [add_sub_cancel_right, symm b i,show ∀ k, k+j-i = j-i+k by intro; abel]
  exact radial hq hu hy hb (j-i) f hf

end CondensedCrown.Shell
