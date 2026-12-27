module
public import QuarticAndSexticTwistsMordell.QstSexticNormalize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

def sIso (k : ℤ) (n : ℕ) : Prop :=
  Nonempty (AddCommGroup.torsion (sCurve k).Point ≃+ ZMod n)

lemma sIso_of_generator {k : ℤ} {n : ℕ} (hn : 0 < n) (P : (sCurve k).Point)
    (ho : addOrderOf P = n)
    (hg : ∀ (x y : ℚ) (h : (sCurve k).Nonsingular x y), IsOfFinAddOrder (Point.some x y h) →
      Point.some x y h ∈ AddSubgroup.zmultiples P) : sIso k n := by
  have hp : P ∈ AddCommGroup.torsion (sCurve k).Point := by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨n, hn, ho ▸ addOrderOf_nsmul_eq_zero P⟩
  let G : AddCommGroup.torsion (sCurve k).Point := ⟨P, hp⟩
  have hG : ∀ Q, Q ∈ AddSubgroup.zmultiples G := by
    rintro ⟨Q, hQ⟩
    rw [AddCommGroup.mem_torsion] at hQ
    have hQ' : Q ∈ AddSubgroup.zmultiples P := by
      cases Q with
      | zero => exact (AddSubgroup.zmultiples P).zero_mem
      | some x y h => exact hg x y h hQ
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ'
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, Subtype.ext hm⟩
  have hcard := addOrderOf_eq_card_of_forall_mem_zmultiples hG
  rw [← AddSubgroup.addOrderOf_coe] at hcard
  exact ⟨(zmodAddEquivOfGenerator hG (hcard.symm.trans ho)).symm⟩

lemma sSameX {k : ℤ} {x y a b : ℚ} (h : (sCurve k).Nonsingular x y)
    {h' : (sCurve k).Nonsingular a b} {H : AddSubgroup (sCurve k).Point}
    (hP : Point.some a b h' ∈ H) (he : x = a) : Point.some x y h ∈ H := by
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).mp he with hp | hp
  · rw [hp]; exact hP
  · rw [hp]; exact H.neg_mem hP

lemma sPoint23 : (sCurve 1).Nonsingular 2 3 := sNonsingular (by decide) (by norm_num)
lemma sPoint01 : (sCurve 1).Nonsingular 0 1 := sNonsingular (by decide) (by norm_num)
lemma sPointNeg : (sCurve 1).Nonsingular (-1) 0 := sNonsingular (by decide) (by norm_num)

lemma sDouble23 : 2 • Point.some 2 3 sPoint23 = Point.some 0 1 sPoint01 := by
  have hy : 3 ≠ (sCurve 1).negY 2 3 := by norm_num [negY, sCurve]
  rw [two_nsmul, Point.add_self_of_Y_ne hy, Point.some.injEq, slope_of_Y_ne rfl hy]
  norm_num [addY, negY, sCurve]

lemma sTriple23 : 3 • Point.some 2 3 sPoint23 = Point.some (-1) 0 sPointNeg := by
  rw [show 3 = 2 + 1 by rfl, add_nsmul, one_smul, sDouble23,
    Point.add_of_X_ne (by norm_num : (0 : ℚ) ≠ 2), Point.some.injEq,
    slope_of_X_ne (by norm_num : (0 : ℚ) ≠ 2)]
  norm_num [addY, negY, sCurve]

lemma sOrder23 : addOrderOf (Point.some 2 3 sPoint23) = 6 := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero (sOrderSix sPoint23 (by norm_num) (by norm_num))
  have h₂ : ¬addOrderOf (Point.some 2 3 sPoint23) ∣ 2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, sDouble23]
    exact Point.some_ne_zero _
  have h₃ : ¬addOrderOf (Point.some 2 3 sPoint23) ∣ 3 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, sTriple23]
    exact Point.some_ne_zero _
  have hu := Nat.le_of_dvd (by decide : 0 < 6) hd
  generalize addOrderOf (Point.some 2 3 sPoint23) = d at *
  interval_cases d <;> norm_num at *

theorem sCyclicSix (hf : sFree 1) : sIso 1 6 := by
  apply sIso_of_generator (by decide) _ sOrder23
  intro x y h ht
  have hp := AddSubgroup.mem_zmultiples (Point.some 2 3 sPoint23)
  have h₂ := (AddSubgroup.zmultiples _).nsmul_mem hp 2
  have h₃ := (AddSubgroup.zmultiples _).nsmul_mem hp 3
  rw [sDouble23] at h₂
  rw [sTriple23] at h₃
  rcases (sTorsion_list (by decide) hf h).mp ht with
    ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨hk, _⟩ | ⟨_, hx⟩
  · apply sSameX h h₃
    apply Odd.pow_injective (show Odd 3 by decide)
    dsimp only
    norm_num at hx ⊢
    linarith
  · exact sSameX h h₂ hx
  · norm_num at hk
  · exact sSameX h hp hx

theorem sCyclicExceptional (hf : sFree (-432)) : sIso (-432) 3 := by
  have h₀ : (sCurve (-432)).Nonsingular 12 36 := sNonsingular (by decide) (by norm_num)
  have ho : addOrderOf (Point.some 12 36 h₀) = 3 :=
    addOrderOf_eq_prime (sOrderThree h₀ (by norm_num) (.inr (by norm_num))) (Point.some_ne_zero _)
  apply sIso_of_generator (by decide) _ ho
  intro x y h ht
  rcases (sTorsion_list (by decide) hf h).mp ht with
    ⟨hc, _⟩ | ⟨hs, _⟩ | ⟨_, hx⟩ | ⟨hk, _⟩
  · exact (sExceptional_not_cu hc).elim
  · exact (sExceptional_not_sq hs).elim
  · exact sSameX h (AddSubgroup.mem_zmultiples _) hx
  · norm_num at hk

theorem sCyclicSquare {k : ℤ} (hk : k ≠ 0) (hf : sFree k) (h₁ : k ≠ 1)
    (hs : sSq k) : sIso k 3 := by
  have hc : ¬ sCu k := fun h => h₁ (sSqCu hk hf hs h)
  have he : k ≠ -432 := by rintro rfl; exact sExceptional_not_sq hs
  obtain ⟨m, hm⟩ := hs
  have hy : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by rintro rfl; simp [hk] at hm)
  have h₀ : (sCurve k).Nonsingular 0 (m : ℚ) := sNonsingular hk (by simp [hm])
  have ho : addOrderOf (Point.some 0 (m : ℚ) h₀) = 3 :=
    addOrderOf_eq_prime (sOrderThree h₀ hy (.inl rfl)) (Point.some_ne_zero _)
  apply sIso_of_generator (by decide) _ ho
  intro x y h ht
  rcases (sTorsion_list hk hf h).mp ht with
    ⟨hc', _⟩ | ⟨_, hx⟩ | ⟨he', _⟩ | ⟨h₁', _⟩
  · contradiction
  · exact sSameX h (AddSubgroup.mem_zmultiples _) hx
  · contradiction
  · contradiction

theorem sCyclicCube {k : ℤ} (hk : k ≠ 0) (hf : sFree k) (h₁ : k ≠ 1)
    (hc : sCu k) : sIso k 2 := by
  have hs : ¬ sSq k := fun h => h₁ (sSqCu hk hf h hc)
  have he : k ≠ -432 := by rintro rfl; exact sExceptional_not_cu hc
  obtain ⟨m, hm⟩ := hc
  have h₀ : (sCurve k).Nonsingular (-(m : ℚ)) 0 := sNonsingular hk (by simp [hm]; ring)
  have ho : addOrderOf (Point.some (-(m : ℚ)) 0 h₀) = 2 :=
    addOrderOf_eq_prime (sOrderTwo h₀ rfl) (Point.some_ne_zero _)
  apply sIso_of_generator (by decide) _ ho
  intro x y h ht
  rcases (sTorsion_list hk hf h).mp ht with
    ⟨_, hx⟩ | ⟨hs', _⟩ | ⟨he', _⟩ | ⟨h₁', _⟩
  · apply sSameX h (AddSubgroup.mem_zmultiples _)
    apply Odd.pow_injective (show Odd 3 by decide)
    dsimp only
    rw [hm, Int.cast_pow] at hx
    linarith
  · contradiction
  · contradiction
  · contradiction

theorem sTrivial {k : ℤ} (hk : k ≠ 0) (hf : sFree k) (h₁ : k ≠ 1) (he : k ≠ -432)
    (hs : ¬ sSq k) (hc : ¬ sCu k) : sIso k 1 := by
  apply sIso_of_generator (by decide) 0 addOrderOf_zero
  intro x y h ht
  have hlist := (sTorsion_list hk hf h).mp ht
  simp [h₁, he, hs, hc] at hlist

open scoped Classical in
noncomputable def sDegree (k : ℤ) : ℕ :=
  if k = 1 then 6 else if k = -432 ∨ sSq k then 3 else if sCu k then 2 else 1

/-- Classification as a group, using all rational points of the curve. -/
theorem sClassification {k : ℤ} (hk : k ≠ 0) (hf : sFree k) : sIso k (sDegree k) := by
  classical
  unfold sDegree
  split
  · subst k; exact sCyclicSix hf
  rename_i hn
  split
  · rename_i h
    rcases h with h | h
    · subst k; exact sCyclicExceptional hf
    · exact sCyclicSquare hk hf hn h
  rename_i h
  split
  · exact sCyclicCube hk hf hn (by assumption)
  · exact sTrivial hk hf hn (fun he => h (.inl he)) (fun hs => h (.inr hs)) (by assumption)

theorem sCyclic_iff {k : ℤ} (hk : k ≠ 0) (hf : sFree k) (n : ℕ) :
    sIso k n ↔ sDegree k = n := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨g⟩ := sClassification hk hf
    have h := Nat.card_congr (g.symm.trans f).toEquiv
    rwa [Nat.card_zmod, Nat.card_zmod] at h
  · rintro rfl
    exact sClassification hk hf


theorem sSix_iff {k : ℤ} (hk : k ≠ 0) (hf : sFree k) :
    sIso k 6 ↔ k = 1 := by
  rw [sCyclic_iff hk hf, sDegree]
  split_ifs <;> simp_all

theorem sThree_iff {k : ℤ} (hk : k ≠ 0) (hf : sFree k) :
    sIso k 3 ↔ k = -432 ∨
      ∃ m : ℤ, 1 < m ∧ k = m ^ 2 ∧ ∀ d : ℤ, d ^ 3 ∣ m → d.natAbs = 1 := by
  constructor
  · rw [sCyclic_iff hk hf, sDegree]
    split
    · norm_num
    rename_i h₁
    split
    · intro hcard
      rename_i h
      rcases h with he | ⟨m, hm⟩
      · exact .inl he
      · right
        have hm' : k = (m.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq, hm]
        refine ⟨m.natAbs, ?_, hm', sSq_cubefree hf hm'⟩
        by_contra! h
        have hh : (m.natAbs : ℤ) = 0 ∨ (m.natAbs : ℤ) = 1 := by omega
        rcases hh with hh | hh <;> rw [hh] at hm' <;> norm_num at hm' <;> contradiction
    · split <;> norm_num
  · rintro (rfl | ⟨m, hm, h, _⟩)
    · exact sCyclicExceptional hf
    · exact sCyclicSquare hk hf (by nlinarith) ⟨m, h⟩

theorem sTwo_iff {k : ℤ} (hk : k ≠ 0) (hf : sFree k) :
    sIso k 2 ↔ ∃ m : ℤ, m ≠ 1 ∧ Squarefree m ∧ k = m ^ 3 := by
  constructor
  · rw [sCyclic_iff hk hf, sDegree]
    split
    · norm_num
    rename_i h₁
    split
    · norm_num
    split
    · intro hcard
      rename_i h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, fun he => h₁ (by rw [hm, he, one_pow]), sCu_squarefree hf hm, hm⟩
    · norm_num
  · rintro ⟨m, hm, _, h⟩
    apply sCyclicCube hk hf _ ⟨m, h⟩
    intro he
    apply hm
    apply Odd.pow_injective (show Odd 3 by decide)
    dsimp only
    rw [← h, he, one_pow]

theorem sOne_iff {k : ℤ} (hk : k ≠ 0) (hf : sFree k) :
    sIso k 1 ↔ k ≠ -432 ∧ ¬ sSq k ∧ ¬ sCu k := by
  constructor
  · rw [sCyclic_iff hk hf, sDegree]
    split
    · norm_num
    split
    · norm_num
    rename_i h
    split
    · norm_num
    · exact fun _ => ⟨fun h' => h (.inl h'), fun h' => h (.inr h'), by assumption⟩
  · rintro ⟨he, hs, hc⟩
    exact sTrivial hk hf (by rintro rfl; exact hs ⟨1, by decide⟩) he hs hc

end QuarticAndSexticTwistsMordell

