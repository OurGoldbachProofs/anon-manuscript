module
public import CongruentNumbersAndThetaLifting.TwistTorsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

open WeierstrassCurve.Affine

variable {n : ℕ} {t d : ℚ}

theorem analytic_zero (B : StrongBSD t d) : B.valueAtOne = 0 ↔ 0 < B.rank := by
  rw [B.vanishing,B.rankOrder]

theorem odd_rank (B : StrongBSD t d) (hw : B.rootNumber = -1) : 0 < B.rank := by
  by_contra! h
  have hz : B.rank = 0 := by omega
  rw [B.parity,hz] at hw
  norm_num at hw

theorem infinite_affine {P : (curve t d).Point} (h : ¬IsOfFinAddOrder P) :
    ∃ x y, (curve t d).Nonsingular x y ∧ y ≠ 0 ∧ P.xRep 0 = x := by
  cases P with
  | zero =>
    exfalso
    exact h (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,by decide,by rw [one_smul]; rfl⟩)
  | some x y e =>
    refine ⟨x,y,e,?_,rfl⟩
    rintro rfl
    exact h (y_zero_finite e)

theorem positive_rank_triangle (hd : |d| < t) (B : StrongBSD t d) (h : 0 < B.rank) :
    Nonempty (Triangle t d) := by
  obtain ⟨_,hP⟩ := B.rankSpec.mp h
  obtain ⟨x,y,e,hy,_⟩ := infinite_affine hP
  exact ⟨fromPoint hd (affine_eq.mp e.1) hy⟩

theorem rank_congruent (hn : 0 < n) (B : StrongBSD n 0) : Congruent n ↔ 0 < B.rank := by
  have hd : |(0:ℚ)| < n := by simpa using hn
  refine ⟨fun h => B.rankSpec.mpr ?_,positive_rank_triangle hd B⟩
  obtain ⟨x,y,e,hy⟩ := (exists_iff_affine hd).mp h
  have he := regular e hy
  exact ⟨Point.some x y he,fun hP => hy ((right_torsion (by positivity) he).mp hP)⟩

theorem tunnell_zero {L : ℝ} (W : TunnellIdentity n L) : L = 0 ↔ Criterion n := by
  rw [W.waldspurger, mul_eq_zero, or_iff_right W.positive.ne', pow_eq_zero_iff (by decide),
    sub_eq_zero]
  unfold Criterion
  norm_cast

theorem tunnell_both_directions (hn : Squarefree n) (B : StrongBSD n 0)
    (W : TunnellIdentity n B.valueAtOne) :
    Congruent n ↔ if n%2 = 1 then 2*countA n = countB n else 2*countC n = countD n := by
  rw [rank_congruent (Nat.pos_of_ne_zero hn.ne_zero) B,← analytic_zero B,tunnell_zero W]
  unfold Criterion counts
  split <;> rfl

theorem five_six_seven (hn : Squarefree n) (h : n%8=5 ∨ n%8=6 ∨ n%8=7)
    (B : StrongBSD n 0) (root : B.rootNumber = rightSign n) :
    B.rootNumber = -1 ∧ 1 ≤ B.rank ∧ Congruent n := by
  have hw : B.rootNumber = -1 := by
    rw [root]
    simp [rightSign,h]
  have hr := odd_rank B hw
  exact ⟨hw,hr,(rank_congruent (Nat.pos_of_ne_zero hn.ne_zero) B).mpr hr⟩

theorem acute_rank (hn : Squarefree n) (h1 : n ≠ 1) (B : StrongBSD (2*n) n) :
    Nonempty (Triangle (2*n) n) ↔ 0 < B.rank := by
  have hp : 0 < (n:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero
  have hd : |(n:ℚ)| < 2*n := by rw [abs_of_pos hp]; linarith
  refine ⟨fun h => B.rankSpec.mpr ?_,positive_rank_triangle hd B⟩
  obtain ⟨x,y,e,hy⟩ := (exists_iff_affine hd).mp h
  have he := regular e hy
  exact ⟨Point.some x y he,fun hP => h1 (acute_exceptions hn hp he hy hP).1⟩

theorem obtuse_rank (ht : 0 < t) (B : StrongBSD (2*t) (-t)) :
    Nonempty (Triangle (2*t) (-t)) ↔ 0 < B.rank := by
  have hd : |-t| < 2*t := by rw [abs_neg,abs_of_pos ht]; linarith
  refine ⟨fun h => B.rankSpec.mpr ?_,positive_rank_triangle hd B⟩
  obtain ⟨x,y,e,hy⟩ := (exists_iff_affine hd).mp h
  have he := regular e hy
  exact ⟨Point.some x y he,fun hP => hy ((obtuse_torsion ht he).mp hP)⟩

#print axioms analytic_zero
#print axioms odd_rank
#print axioms infinite_affine
#print axioms positive_rank_triangle
#print axioms rank_congruent
#print axioms tunnell_zero
#print axioms tunnell_both_directions
#print axioms five_six_seven
#print axioms acute_rank
#print axioms obtuse_rank

end CongruentNumbersAndThetaLifting
