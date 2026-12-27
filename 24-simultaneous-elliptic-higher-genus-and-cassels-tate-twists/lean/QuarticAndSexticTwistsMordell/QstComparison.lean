module
public import QuarticAndSexticTwistsMordell.QstPrimary
public import QuarticAndSexticTwistsMordell.QstCover
public import QuarticAndSexticTwistsMordell.QstSexticClass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

theorem model6129_free : sFree 6129 := by
  intro d hd
  have hh := Int.natAbs_le_of_dvd_ne_zero hd (by decide)
  rw [Int.natAbs_pow] at hh
  have hlt : d.natAbs < 5 := by
    by_contra! he
    exact (by decide : ¬ 5 ^ 6 ≤ Int.natAbs 6129) ((Nat.pow_le_pow_left he 6).trans hh)
  have hl : -4 ≤ d := by omega
  have hu : d ≤ 4 := by omega
  interval_cases d <;> first | rfl | contradiction

theorem target_trivial (L : Lattice (sCurve 6129).Point 0) (P : (sCurve 6129).Point) :
    P = 0 := by
  have hs : ¬sSq 6129 := by
    rintro ⟨m,h⟩
    have e := congrArg (Int.cast : ℤ → ZMod 11) h
    push_cast at e
    exact (show ∀ z : ZMod 11, 6129 ≠ z ^ 2 by decide) _ e
  have hc : ¬sCu 6129 := by
    rintro ⟨m,h⟩
    have ha : 18 < m := (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
      (by rw [← h]; decide)
    have hb : m < 19 := (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
      (by rw [← h]; decide)
    omega
  obtain ⟨e⟩ := sTrivial (by decide : (6129 : ℤ) ≠ 0) model6129_free (by decide)
    (by decide) hs hc
  have ht := (L.kernel P).mp (by exact Subsingleton.elim _ _)
  let T : AddCommGroup.torsion (sCurve 6129).Point := ⟨P,(AddCommGroup.mem_torsion P).mpr ht⟩
  have hz : T = 0 := e.injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val hz

theorem cover_obstruction (L : Lattice (sCurve 6129).Point 0) (x y z : ℤ)
    (hc : coverForm x y = z^3) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hn : ¬ (x ≠ 0 ∨ y ≠ 0) := by
    intro h
    obtain ⟨P,hP⟩ := cover_point hc h
    exact hP (target_trivial L P)
  push Not at hn
  obtain ⟨rfl,rfl⟩ := hn
  simp [coverForm] at hc
  exact ⟨rfl,rfl,eq_zero_of_pow_eq_zero hc.symm⟩

variable {A B C T H : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup T] [AddCommGroup H]

theorem sha_three_227
    (F : IsogenyComparison 3 (3*3) 1 A B C (sCurve 6129).Point T H)
    (hc : Nat.card C = 5) (L : Lattice (sCurve 6129).Point 0) :
    Nat.card B = 1 ∧ Nat.card A = 9 ∧ Nonempty (T ≃+ (Fin 2 → ZMod 3)) := by
  classical
  let hC : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype C := Fintype.ofFinite _
  have hz (b : B) : b = 0 := by
    apply F.idealInj
    rw [map_zero]
    have h₅ : (5 : ℕ) • F.ideal b = 0 := by
      have hh : Fintype.card C = 5 := Nat.card_eq_fintype_card.symm.trans hc
      rw [← hh]
      exact card_nsmul_eq_zero
    have h₃ : (3 : ℕ) • F.ideal b = 0 := by rw [← map_nsmul, F.dualTorsion, map_zero]
    calc
      _ = (3 : ℕ) • F.ideal b + 3 • F.ideal b - 5 • F.ideal b := by abel
      _ = 0 := by rw [h₃,h₅]; simp
  have hb : Nat.card B = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => (hz a).trans (hz b).symm⟩,⟨0⟩⟩
  have ha := F.ratio
  rw [hb, mul_one, one_mul] at ha
  have hi : Function.Injective F.forget := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a he
    obtain ⟨P,rfl⟩ := (F.exactKummer a).mp he
    rw [target_trivial L P, map_zero]
  have hs : Function.Surjective F.forget := by
    intro t
    obtain ⟨b,h⟩ := F.localImage t
    apply (F.exactPush t).mp
    rw [← h, hz b, map_zero]
  let e := AddEquiv.ofBijective F.forget ⟨hi,hs⟩
  let _ : Module (ZMod 3) A := AddCommGroup.zmodModule F.torsion
  let hA : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let _ : Module.Finite (ZMod 3) A := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod 3) A = 2 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod] at ha
    exact ha
  exact ⟨hb,ha,⟨e.symm.trans (Module.finBasisOfFinrankEq (ZMod 3) A hdim).equivFun.toAddEquiv⟩⟩

end QuarticAndSexticTwistsMordell
