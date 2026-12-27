module

public import QuarticAndSexticTwistsMordell.QstQuarticIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

abbrev qTor (D : ℤ) := AddCommGroup.torsion (qCurve D).Point

def qLift {G : Type} [AddCommGroup G] {n : ℕ} [NeZero n] (P : G) (hp : n • P = 0) :
    ZMod n →+ G :=
  AddMonoidHom.mk' (fun a : ZMod n => a.val • P) (by
    intro a b
    rw [ZMod.val_add, ← add_smul]
    generalize a.val + b.val = m
    calc
      (m % n) • P = (m % n + m / n * n) • P := by rw [add_smul, mul_smul, hp]; simp
      _ = m • P := by rw [Nat.mod_add_div' m n])

lemma qMakeIso {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G] (f : G →+ H)
    (hinj : ∀ g, f g = 0 → g = 0)
    (hsur : ∀ P, IsOfFinAddOrder P → ∃ g, f g = P) :
    Nonempty (AddCommGroup.torsion H ≃+ G) := by
  have hf (g : G) : f g ∈ AddCommGroup.torsion H :=
    (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨_, (isOfFinAddOrder_of_finite g).addOrderOf_pos, by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]⟩)
  refine ⟨(AddEquiv.ofBijective (f.codRestrict _ hf) ⟨?_, ?_⟩).symm⟩
  · exact fun _ _ e => (injective_iff_map_eq_zero f).mpr hinj (congrArg Subtype.val e)
  · rintro ⟨P, hP⟩
    obtain ⟨g, hg⟩ := hsur P ((AddCommGroup.mem_torsion _).mp hP)
    exact ⟨g, Subtype.ext hg⟩

lemma qCyclicTwo {D : ℤ} (hf : qFourthFree D) (hne : D ≠ -4) (hn : ¬ IsSquare D) :
    Nonempty (qTor D ≃+ ZMod 2) := by
  let h₀ : (qCurve D).Nonsingular 0 0 := qSmooth (qParamNe hf) (by simp)
  let A := Point.some 0 0 h₀
  let f : ZMod 2 →+ (qCurve D).Point := qLift A (qDoubleZero h₀ rfl)
  have e1 : f 1 = A := by
    change (1 : ZMod 2).val • A = A
    simp [show (1 : ZMod 2).val = 1 by decide]
  apply qMakeIso f
  · intro g hg
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 from by decide) g with h | h
    · exact h
    · rw [h, e1] at hg
      exact False.elim (Point.some_ne_zero h₀ hg)
  · rintro (_ | ⟨x, y, h⟩) ht
    · exact ⟨0, map_zero f⟩
    rcases (qFullList hf h).mp ht with ⟨hy, hx | hx⟩ | ⟨hd, _⟩
    · exact ⟨1, e1.trans (by subst x y; rfl)⟩
    · exact (hn (Rat.isSquare_intCast_iff.mp ⟨x, hx.symm.trans (sq _)⟩)).elim
    · exact (hne hd).elim

lemma qKlein {D : ℤ} (hf : qFourthFree D) (hs : IsSquare D) :
    Nonempty (qTor D ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨m, hm, _, hD⟩ := (qSquarefreeRoot hf).mp hs
  have hne : D ≠ -4 := by rw [hD]; nlinarith
  have hmq : (m : ℚ) ≠ 0 := by positivity
  have hm2 : (m : ℚ) ^ 2 = D := by rw [hD]; push_cast; rfl
  let h₀ : (qCurve D).Nonsingular 0 0 := qSmooth (qParamNe hf) (by simp)
  let h₁ : (qCurve D).Nonsingular m 0 := qSmooth (qParamNe hf) (by simp [hm2])
  let h₂ : (qCurve D).Nonsingular (-m) 0 := qSmooth (qParamNe hf) (by simp [hm2])
  let A := Point.some 0 0 h₀
  let B := Point.some _ _ h₁
  let C := Point.some _ _ h₂
  have hAB : A + B = C := by
    unfold A B C
    rw [Point.add_of_X_ne (Ne.symm hmq), Point.some.injEq, slope_of_X_ne (Ne.symm hmq)]
    simp [addY, negY, qCurve]
  let f : ZMod 2 × ZMod 2 →+ (qCurve D).Point :=
    (qLift A (qDoubleZero h₀ rfl)).coprod (qLift B (qDoubleZero h₁ rfl))
  have e1 : f (1, 0) = A := by
    change (1 : ZMod 2).val • A + (0 : ZMod 2).val • B = A
    simp [show (1 : ZMod 2).val = 1 by decide]
  have e2 : f (0, 1) = B := by
    change (0 : ZMod 2).val • A + (1 : ZMod 2).val • B = B
    simp [show (1 : ZMod 2).val = 1 by decide]
  have e3 : f (1, 1) = C := by
    rw [show ((1, 1) : ZMod 2 × ZMod 2) = (1, 0) + (0, 1) by decide,
      map_add, e1, e2, hAB]
  apply qMakeIso f
  · intro g hg
    have hc : ∀ g : ZMod 2 × ZMod 2, g = 0 ∨ g = (1, 0) ∨ g = (0, 1) ∨ g = (1, 1) := by decide
    rcases hc g with h | h | h | h
    · exact h
    · exact (Point.some_ne_zero h₀ (e1.symm.trans (h ▸ hg))).elim
    · exact (Point.some_ne_zero h₁ (e2.symm.trans (h ▸ hg))).elim
    · exact (Point.some_ne_zero h₂ (e3.symm.trans (h ▸ hg))).elim
  · rintro (_ | ⟨x, y, h⟩) ht
    · exact ⟨0, map_zero f⟩
    rcases (qFullList hf h).mp ht with ⟨hy, hx | hx⟩ | ⟨hd, _⟩
    · exact ⟨(1, 0), e1.trans (by subst x y; rfl)⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hm2.symm) with rfl | rfl
      · exact ⟨(0, 1), e2.trans (by subst y; rfl)⟩
      · exact ⟨(1, 1), e3.trans (by subst y; rfl)⟩
    · exact (hne hd).elim

lemma qCyclicFour (hf : qFourthFree (-4)) : Nonempty (qTor (-4) ≃+ ZMod 4) := by
  let h₀ : (qCurve ((-4 : ℤ) : ℚ)).Nonsingular 0 0 := qSmooth (qParamNe hf) (by norm_num)
  let h₁ : (qCurve ((-4 : ℤ) : ℚ)).Nonsingular 2 4 := qSmooth (qParamNe hf) (by norm_num)
  let h₂ : (qCurve ((-4 : ℤ) : ℚ)).Nonsingular 2 (-4) := qSmooth (qParamNe hf) (by norm_num)
  let A := Point.some _ _ h₀
  let B := Point.some _ _ h₁
  let C := Point.some _ _ h₂
  have hBB : 2 • B = A := by
    obtain ⟨_, e⟩ := qDouble h₁ (by norm_num)
    unfold B A
    rw [e, Point.some.injEq]
    norm_num [qDY, qDX]
  have h4 : 4 • B = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, mul_smul, hBB]
    exact qDoubleZero h₀ rfl
  let f := qLift B h4
  have e1 : f 1 = B := one_nsmul _
  have e2 : f 2 = A := hBB
  have e3 : f 3 = C := by
    change 3 • B = C
    have hC : C = -B := by
      unfold B C
      rw [Point.neg_some, Point.some.injEq]
      norm_num [qCurve, negY]
    rw [hC, ← add_eq_zero_iff_eq_neg, ← succ_nsmul]
    exact h4
  apply qMakeIso f
  · intro g hg
    have hc : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases hc g with h | h | h | h
    · exact h
    · exact (Point.some_ne_zero h₁ (e1.symm.trans (h ▸ hg))).elim
    · exact (Point.some_ne_zero h₀ (e2.symm.trans (h ▸ hg))).elim
    · exact (Point.some_ne_zero h₂ (e3.symm.trans (h ▸ hg))).elim
  · rintro (_ | ⟨x, y, h⟩) ht
    · exact ⟨0, map_zero f⟩
    rcases (qFullList hf h).mp ht with ⟨hy, hx | hx⟩ | ⟨_, hx, hy | hy⟩
    · exact ⟨2, e2.trans (by subst x y; rfl)⟩
    · norm_num at hx
      nlinarith [sq_nonneg x]
    · exact ⟨1, e1.trans (by subst x y; rfl)⟩
    · exact ⟨3, e3.trans (by subst x y; rfl)⟩

lemma qFourNotKilled {G : Type} [AddCommGroup G] (e : G ≃+ ZMod 4)
    (h : ∀ a : G, 2 • a = 0) : False := by
  have he := congrArg e (h (e.symm 1))
  rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at he
  exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) he

lemma qFourNotKlein {G : Type} [AddCommGroup G] (f : Nonempty (G ≃+ ZMod 4))
    (g : Nonempty (G ≃+ ZMod 2 × ZMod 2)) : False := by
  obtain ⟨e⟩ := f
  obtain ⟨e'⟩ := g
  exact qFourNotKilled (e'.symm.trans e) (by decide)

lemma qFourNotTwo {G : Type} [AddCommGroup G] (f : Nonempty (G ≃+ ZMod 4))
    (g : Nonempty (G ≃+ ZMod 2)) : False := by
  obtain ⟨e⟩ := f
  obtain ⟨e'⟩ := g
  exact qFourNotKilled (e'.symm.trans e) (by decide)

lemma qKleinNotTwo {G : Type} [AddCommGroup G] (f : Nonempty (G ≃+ ZMod 2 × ZMod 2))
    (g : Nonempty (G ≃+ ZMod 2)) : False := by
  obtain ⟨e⟩ := f
  obtain ⟨e'⟩ := g
  have h := Fintype.card_congr (e.symm.trans e').toEquiv
  simp [ZMod.card] at h

/-- The three mutually exclusive rational torsion groups, with both implications. -/
theorem qTorsionClassification {D : ℤ} (hf : qFourthFree D) :
    (Nonempty (qTor D ≃+ ZMod 4) ↔ D = -4) ∧
    (Nonempty (qTor D ≃+ ZMod 2 × ZMod 2) ↔ IsSquare D) ∧
    (Nonempty (qTor D ≃+ ZMod 2) ↔ D ≠ -4 ∧ ¬ IsSquare D) := by
  have h4 : D = -4 → Nonempty (qTor D ≃+ ZMod 4) := by
    rintro rfl
    exact qCyclicFour hf
  have h2 := qCyclicTwo hf
  have hk := qKlein hf
  refine ⟨⟨?_, h4⟩, ⟨?_, hk⟩, ⟨?_, fun h => h2 h.1 h.2⟩⟩
  · intro f
    by_contra hd
    by_cases hs : IsSquare D
    · exact qFourNotKlein f (hk hs)
    · exact qFourNotTwo f (h2 hd hs)
  · intro g
    by_contra hs
    by_cases hd : D = -4
    · exact qFourNotKlein (h4 hd) g
    · exact qKleinNotTwo g (h2 hd hs)
  · exact fun h => ⟨fun hd => qFourNotTwo (h4 hd) h, fun hs => qKleinNotTwo (hk hs) h⟩

end QuarticAndSexticTwistsMordell
