module
public import CubicTwistsAndSumOfTwoCubes.CtcFirstDescent
public import CubicTwistsAndSumOfTwoCubes.CtcRotations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma level_regular {n : ℕ} (hn : CubeFree n) (h3 : 3 ≤ n)
    {r : ℚ} (he : RationalLevel n r) : r ≠ 0 ∧ r^2 ≠ 1 := by
  obtain ⟨X,h⟩ := he
  constructor
  · intro hr
    rw [hr] at h
    have eq := cube_rigidity hn (free_prime Nat.prime_two) (X/12) (by norm_num; linarith)
    omega
  · intro hr
    rw [hr] at h
    have eq := cube_rigidity hn free_one (X/12) (by norm_num; linarith)
    omega

def FirstLift (n : ℕ) := ∀ {x y : ℚ}, y ≠ 0 → x^3+y^3=n →
    ∃ s : ℚ, s^2 ≠ 1 ∧ (x-y)/(x+y) = second s

def SecondLift (n : ℕ) := ∀ {s : ℚ}, s^2 ≠ 1 → RationalLevel n (second s) →
    ∃ r : ℚ, RationalLevel n r ∧ r^2 ≠ 1 ∧ second (first r) = second s

lemma level_lower {n : ℕ} (hf : CubeFree n) (f : FirstLift n) (g : SecondLift n)
    (h3 : 3 ≤ n)
    {r : ℚ} (h : RationalLevel n r) :
    ∃ u : ℚ, RationalLevel n u ∧ (padicValRat 3 u).natAbs < (padicValRat 3 r).natAbs := by
  have hn := hf.1
  have hne := (level_regular hf h3 h).2
  obtain ⟨X,hX⟩ := h
  let Y := 36*(n:ℚ)*r
  have he : Y^2 = X^3 - 432*n^2 := by unfold Y; rw [hX]; ring
  have hx := Xpos hn he
  let x := leftCube n X Y
  let y := rightCube n X Y
  have hy : y ≠ 0 := by
    unfold y rightCube Y
    intro e
    have hz := (div_eq_zero_iff.mp e).resolve_right (by positivity)
    have hr : r = 1 := by
      apply mul_left_cancel₀ (by positivity : 36*(n:ℚ) ≠ 0)
      linarith
    exact hne (by rw [hr]; norm_num)
  obtain ⟨s,hse,hsr⟩ := f hy (fromCurve hn he)
  have eq : r = second s := by
    have ht := (curveRound (Y := Y) hn hx).2
    change 36*(n:ℚ)*(x-y)/(x+y) = 36*n*r at ht
    rw [mul_div_assoc] at ht
    exact (mul_left_cancel₀ (by positivity : 36*(n:ℚ) ≠ 0) ht).symm.trans hsr
  have hl : RationalLevel n (second s) := eq ▸ (show RationalLevel n r from ⟨X,hX⟩)
  obtain ⟨u,hu,heq,htr⟩ := g hse hl
  rw [eq,← htr]
  exact ⟨u,hu,(escape_three (level_regular hf h3 hu).1 heq).2.2⟩

theorem descent {n : ℕ} (hf : CubeFree n) (f : FirstLift n) (g : SecondLift n)
    (h3 : 3 ≤ n) : ¬SumCubes n := by
  classical
  rintro ⟨x,y,he⟩
  have hn := hf.1
  let X := toX n x y
  let Y := toY n x y
  have eq : Y^2 = X^3 - 432*(n:ℚ)^2 := by
    simpa [sub_eq_add_neg] using curveEq (toCurve hn he)
  have hl : RationalLevel n (Y/(36*n)) := by
    refine ⟨X,?_⟩
    field_simp
    linarith
  let P := fun m : ℕ => ∃ r : ℚ, RationalLevel n r ∧ (padicValRat 3 r).natAbs = m
  have ex : ∃ m, P m := ⟨_,_,hl,rfl⟩
  obtain ⟨r,hr,hv⟩ := Nat.find_spec ex
  obtain ⟨u,hu,hi⟩ := level_lower hf f g h3 hr
  rw [hv] at hi
  exact Nat.find_min ex hi ⟨u,hu,rfl⟩

theorem single_descent {p n : ℕ} (hs : single p n) (h3 : 3 ≤ n) : ¬SumCubes n :=
  descent (single_free hs) (fun a b => inverse_second hs a b)
    (fun a b => inverse_triple hs a b) h3

theorem inert_prime_not_sum {p : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (h : p%9 = 2 ∨ p%9 = 5) : ¬SumCubes p := by
  have := hp.two_le
  exact single_descent (p := p) ⟨hp,.inl rfl,.inl (by omega),by omega,by omega,by omega⟩ (by omega)

theorem inert_square_not_sum {p : ℕ} (hp : p.Prime)
    (h : p%9 = 2 ∨ p%9 = 5) : ¬SumCubes (p^2) := by
  have := hp.two_le
  apply single_descent (p := p) _ (by nlinarith)
  refine ⟨hp,.inr rfl,.inl (by omega),?_⟩
  rw [Nat.pow_mod]
  rcases h with h|h <;> rw [h] <;> decide

theorem three_not_sum : ¬SumCubes 3 :=
  single_descent (p := 3) ⟨Nat.prime_three,.inl rfl,.inr rfl,by decide⟩ (by decide)

theorem small_exclusions :
    ¬SumCubes 3 ∧ ¬SumCubes 4 ∧ ¬SumCubes 5 ∧ ¬SumCubes 11 ∧ ¬SumCubes 23 ∧
    ¬SumCubes 25 ∧ ¬SumCubes 29 ∧ ¬SumCubes 41 ∧ ¬SumCubes 47 ∧ ¬SumCubes 59 :=
  ⟨three_not_sum,inert_square_not_sum (p := 2) (by decide) (by decide),
    inert_prime_not_sum (by decide) (by decide) (by decide),
    inert_prime_not_sum (by decide) (by decide) (by decide),
    inert_prime_not_sum (by decide) (by decide) (by decide),
    inert_square_not_sum (p := 5) (by decide) (by decide),
    inert_prime_not_sum (by decide) (by decide) (by decide),
    inert_prime_not_sum (by decide) (by decide) (by decide),
    inert_prime_not_sum (by decide) (by decide) (by decide),
    inert_prime_not_sum (by decide) (by decide) (by decide)⟩

end CubicTwistsAndSumOfTwoCubes
