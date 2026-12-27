module
public import EffectiveModularCurvesAndIsogenies.LevelFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

abbrev Chart (m : ℕ) := ZMod m ⊕ {x : ZMod m // ¬IsUnit x}

def column {m : ℕ} : Chart m → ZMod m × ZMod m
  | .inl x => (1,x)
  | .inr x => (x.val,1)

theorem chart_card {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card (Chart (p^e)) = indexFactor p e := by
  classical
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have eq : Fintype.card {x : ZMod (p^e) // IsUnit x} =
      Fintype.card (ZMod (p^e))ˣ :=
    Fintype.card_congr (show {x : ZMod (p^e) // IsUnit x} ≃ (ZMod (p^e))ˣ from
      ⟨fun x => x.property.unit, fun u => ⟨u.val, u.isUnit⟩,
        fun x => Subtype.ext rfl, fun u => Units.ext rfl⟩)
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, eq, ZMod.card_units_eq_totient, ZMod.card,
    Nat.totient_prime_pow hp he]
  have h : p^(e-1) * p = p^e := by rw [← pow_succ, Nat.sub_add_cancel he]
  unfold indexFactor
  rw [Nat.mul_sub, mul_add, h, mul_one]
  have : p^(e-1) ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
  omega

theorem distinct_columns {m : ℕ} (x y : Chart m)
    (h : (column x).1 * (column y).2 = (column x).2 * (column y).1) : x = y := by
  cases x <;> cases y <;> simp [column] at h ⊢
  · exact h.symm
  · exact False.elim (by
      rename_i _ z
      exact z.property (isUnit_of_mul_isUnit_right (h ▸ isUnit_one)))
  · exact False.elim (by
      rename_i z _
      exact z.property (isUnit_of_mul_isUnit_left (h.symm ▸ isUnit_one)))
  · exact Subtype.ext h

theorem column_cover {m : ℕ} [IsLocalRing (ZMod m)] (a b c d : ZMod m)
    (h : a*d - b*c = 1) :
    ∃ z : Chart m, (column z).1*c = (column z).2*a := by
  by_cases ha : IsUnit a
  · refine ⟨Sum.inl (c * (↑ha.unit⁻¹ : ZMod m)), ?_⟩
    simp [column, mul_assoc]
  · rw [sub_eq_add_neg] at h
    have hc : IsUnit c := by
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (h.symm ▸ isUnit_one) with hd|hc
      · exact False.elim (ha (isUnit_of_mul_isUnit_left hd))
      · exact isUnit_of_mul_isUnit_right (by simpa using hc.neg)
    have hz : ¬IsUnit (a * (↑hc.unit⁻¹ : ZMod m)) :=
      fun t => ha (isUnit_of_mul_isUnit_left t)
    refine ⟨Sum.inr ⟨_,hz⟩, ?_⟩
    simp [column, mul_assoc]

theorem lift_multiple {a m : ℕ} (h : a.Coprime m) (x : ZMod m) :
    ∃ y : ℤ, (y : ZMod a) = 0 ∧ (y : ZMod m) = x := by
  have hu := (ZMod.isUnit_iff_coprime a m).mpr h
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective ((↑hu.unit⁻¹ : ZMod m)*x)
  refine ⟨a*b, by simp, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, hb, ← mul_assoc]
  simp

theorem chart_lift {a m : ℕ} (h : a.Coprime m) (z : Chart m) :
    ∃ g : Gamma0 a, ((g.val 0 0 : ZMod m), (g.val 1 0 : ZMod m)) = column z := by
  obtain ⟨y,hy,hc⟩ := lift_multiple h (column z).2
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective ((column z).1-1)
  let g : SL(2, ℤ) := ⟨!![1+x*y,x;y,1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ Gamma0 a := Gamma0_mem.mpr hy
  refine ⟨⟨g,hg⟩, ?_⟩
  change (((1+x*y : ℤ) : ZMod m), (y : ZMod m)) = _
  rw [Int.cast_add, Int.cast_one, Int.cast_mul, hx, hc]
  cases z <;> simp [column]

#print axioms chart_card
#print axioms distinct_columns
#print axioms column_cover
#print axioms lift_multiple
#print axioms chart_lift
end EffectiveModularCurvesAndIsogenies
