module
public import CubicTwistsAndSumOfTwoCubes.CtcOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open WeierstrassCurve Affine AddCommGroup AddSubgroup

lemma cube_rigidity {n m : ℕ} (hn : CubeFree n) (hm : CubeFree m)
    (q : ℚ) (he : q^3 = (n : ℚ)^2 / (m : ℚ)^2) : n = m := by
  apply Nat.eq_of_factorization_eq hn.1.ne' hm.1.ne'
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    have hn' := hn.1
    have hm' := hm.1
    have e := congrArg (padicValRat p) he
    rw [padicValRat.pow, padicValRat.div (by positivity) (by positivity),
      padicValRat.pow, padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat,
      ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp] at e
    have := hn.2 p hp
    have := hm.2 p hp
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

lemma free_one : CubeFree 1 := ⟨by decide, fun _ _ => by simp⟩

lemma free_prime {p : ℕ} (hp : p.Prime) : CubeFree p := by
  refine ⟨hp.pos, fun q _ => ?_⟩
  by_cases h : q = p
  · rw [h, hp.factorization_self]; decide
  · simp [hp.factorization, Ne.symm h]

lemma finite_coordinates {n : ℕ} (hn : CubeFree n) {x y : ℚ}
    (h : (cubic (-432*(n:ℚ)^2)).Nonsingular x y) (hf : IsOfFinAddOrder (Point.some x y h)) :
    (n = 2 ∧ x = 12 ∧ y = 0) ∨ (n = 1 ∧ x = 12 ∧ (y = 36 ∨ y = -36)) := by
  have inj := (show Odd 3 by decide).pow_injective (R := ℚ)
  rcases torsion_ratio hn.1 hf with hz|hz
  · obtain ⟨hy,e⟩ := ratio_zero hn.1 h hz
    have he := cube_rigidity hn (free_prime (show Nat.Prime 2 by decide)) (x/12)
      (by norm_num; simpa using e)
    subst n
    have : x/12 = 1 := inj (by norm_num at e ⊢; linarith)
    exact .inl ⟨rfl, by linarith, hy⟩
  · obtain ⟨hy,e⟩ := ratio_unit hn.1 h hz
    have he := cube_rigidity hn free_one (x/12) (by simpa using e)
    subst n
    have : x/12 = 1 := inj (by simpa using e)
    norm_num at hy
    exact .inr ⟨rfl, by linarith, by grind +ring⟩

theorem torsion_trivial {n : ℕ} (hn : CubeFree n) (h3 : 3 ≤ n) (P : E n) :
    IsOfFinAddOrder P ↔ P = 0 := by
  refine ⟨?_, by rintro rfl; simp⟩
  intro hf
  cases P with
  | zero => rfl
  | some x y h => rcases finite_coordinates hn h hf with a|a <;> omega

theorem sum_iff_infinite {n : ℕ} (hn : CubeFree n) (h3 : 3 ≤ n) :
    SumCubes n ↔ ∃ P : E n, ¬IsOfFinAddOrder P := by
  rw [sum_iff_point hn.1]
  simp only [torsion_trivial hn h3, ne_eq]

def genOne : E 1 := .some 12 36 (regular (by norm_num) (by norm_num))
def genTwo : E 2 := .some 12 0 (regular (by norm_num) (by norm_num))

lemma order_one : addOrderOf genOne = 3 :=
  addOrderOf_eq_prime (flex _ (by norm_num : (36 : ℚ) ≠ 0) (by norm_num)) (Point.some_ne_zero _)

lemma order_two : addOrderOf genTwo = 2 := by
  apply addOrderOf_eq_prime _ (Point.some_ne_zero _)
  rw [two_smul]
  apply Point.add_self_of_Y_eq
  simp [negY, cubic]

theorem one_torsion : torsion (E 1) = zmultiples genOne := by
  refine le_antisymm ?_ (zmultiples_le.mpr ((mem_torsion _).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3,by decide,(addOrderOf_eq_prime_iff.mp order_one).1⟩)))
  intro P h
  cases P with
  | zero => exact zero_mem _
  | some x y g =>
    obtain h'|⟨_,rfl,h'⟩ := finite_coordinates free_one g ((mem_torsion _).mp h)
    · omega
    rcases h' with rfl|rfl
    · exact mem_zmultiples _
    have e : Point.some 12 (-36) g = -genOne := by
      unfold genOne
      rw [Point.neg_some, Point.some.injEq]
      norm_num [negY,cubic]
    rw [e]
    exact neg_mem (mem_zmultiples _)

theorem two_torsion : torsion (E 2) = zmultiples genTwo := by
  refine le_antisymm ?_ (zmultiples_le.mpr ((mem_torsion _).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,(addOrderOf_eq_prime_iff.mp order_two).1⟩)))
  intro P h
  cases P with
  | zero => exact zero_mem _
  | some x y g =>
    obtain ⟨_,rfl,rfl⟩|h' := finite_coordinates (free_prime (by decide : Nat.Prime 2)) g
      ((mem_torsion _).mp h)
    · exact mem_zmultiples _
    · omega

lemma cyclic_model {G : Type} [AddCommGroup G] (P : G) {d : ℕ}
    (h : addOrderOf P = d) : Nonempty (↥(zmultiples P) ≃+ ZMod d) := by
  subst d
  rw [← Nat.card_zmultiples]
  exact ⟨(zmodAddCyclicAddEquiv inferInstance).symm⟩

theorem torsion_models :
    Nonempty (↥(torsion (E 1)) ≃+ ZMod 3) ∧ Nonempty (↥(torsion (E 2)) ≃+ ZMod 2) := by
  rw [one_torsion, two_torsion]
  exact ⟨cyclic_model _ order_one, cyclic_model _ order_two⟩

theorem exceptional_sums : SumCubes 1 ∧ SumCubes 2 :=
  ⟨⟨1,0,by norm_num⟩, ⟨1,1,by norm_num⟩⟩

end CubicTwistsAndSumOfTwoCubes
