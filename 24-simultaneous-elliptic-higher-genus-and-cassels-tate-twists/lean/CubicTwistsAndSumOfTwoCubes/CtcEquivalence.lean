module
public import CubicTwistsAndSumOfTwoCubes.CtcEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open WeierstrassCurve Affine

abbrev Pairs (n : ℕ) := {v : ℚ × ℚ // v.1^3+v.2^3=n}
abbrev Nonzero (n : ℕ) := {P : E n // P ≠ 0}

def forward {n : ℕ} (hn : 0 < n) (v : Pairs n) : Nonzero n :=
  ⟨.some _ _ (toCurve hn v.property),Point.some_ne_zero _⟩

def backwardMap {n : ℕ} (hn : 0 < n) : Nonzero n → Pairs n
  | ⟨.zero,h⟩ => (h rfl).elim
  | ⟨.some X Y h,_⟩ => ⟨(leftCube n X Y,rightCube n X Y),
      fromCurve hn (by simpa [sub_eq_add_neg] using curveEq h)⟩

def equivalence {n : ℕ} (hn : 0 < n) : Pairs n ≃ Nonzero n where
  toFun := forward hn
  invFun := backwardMap hn
  left_inv v := Subtype.ext (Prod.ext (cubesRound hn v.property).1 (cubesRound hn v.property).2)
  right_inv v := by
    obtain ⟨P,hP⟩ := v
    cases P with
    | zero => exact (hP rfl).elim
    | some X Y h =>
      have hx := Xpos (Y := Y) (X := X) hn (by simpa [sub_eq_add_neg] using curveEq h)
      apply Subtype.ext
      simp only [forward,backwardMap,Point.some.injEq]
      exact curveRound hn hx

theorem opposite_pair {n : ℕ} (hn : 0 < n) (v : Pairs n) :
    (forward hn ⟨v.val.swap,by simpa [add_comm] using v.property⟩).val =
    -(forward hn v).val := by
  simp only [forward,Point.neg_some,Point.some.injEq,Prod.fst_swap,Prod.snd_swap]
  simpa [negY,cubic] using mirror n v.val.1 v.val.2

lemma one_finite (P : E 1) : IsOfFinAddOrder P := by
  by_cases he : P = 0
  · rw [he]; simp
  let e := equivalence (by decide : 0 < 1)
  obtain ⟨⟨⟨x,y⟩,h⟩,eq⟩ := e.surjective ⟨P,he⟩
  rw [← show (forward (by decide : 0 < 1) ⟨(x,y),h⟩).val = P from congrArg Subtype.val eq]
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨3,by decide,?_⟩
  have hxy := fermat_one (x := x) (y := y) (by simpa using h)
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    apply flex <;> norm_num [toX,toY]

theorem exceptional_rank (D : StrongBSD) : D.rank 1 = 0 ∧ D.rank 2 = 0 := by
  have h₁ : ¬0 < D.rank 1 := by
    rw [D.mordellWeil 1 free_one]
    exact fun ⟨P,hP⟩ => hP (one_finite P)
  have h₂ : ¬0 < D.rank 2 := by
    rw [D.mordellWeil 2 (free_prime Nat.prime_two)]
    exact fun ⟨P,hP⟩ => hP (two_finite P)
  omega

theorem exceptional_uniqueness (x y : ℚ) :
    (x^3+y^3=1 ↔ (x=1 ∧ y=0) ∨ (x=0 ∧ y=1)) ∧
    (x^3+y^3=2 ↔ x=1 ∧ y=1) := by
  exact ⟨⟨fermat_one,by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num⟩,
    ⟨euler_two,by rintro ⟨rfl,rfl⟩; norm_num⟩⟩

end CubicTwistsAndSumOfTwoCubes
