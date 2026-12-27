module
public import CubicTwistsAndSumOfTwoCubes.CtcInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open AddCommGroup

variable {V A : Type} [AddCommGroup V] [AddCommGroup A] {r : ℕ}

def killed (A : Type) [AddCommGroup A] : AddSubgroup A where
  carrier := {a | (3 : ℕ) • a = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (3 : ℕ) • (x+y) = 0
    rw [nsmul_add, show (3 : ℕ) • x = 0 from hx, show (3 : ℕ) • y = 0 from hy, add_zero]
  neg_mem' := by
    intro x hx
    change (3 : ℕ) • (-x) = 0
    rw [smul_neg, show (3 : ℕ) • x = 0 from hx, neg_zero]

lemma range_three (D : DescentData3 V A r) : D.kummer.range = killed A := by
  ext a
  exact D.image a

lemma radical_lower (D : DescentData3 V A r) : D.kummer.ker ≤ D.ct.ker := by
  intro v hv
  exact D.vanishes v 0 (by rw [smul_zero]; exact hv)

lemma rank_bound (D : DescentData3 V A r) [Finite V] {e : ℕ}
    (h : Nat.card D.ct.ker = 3^e) : r ≤ e := by
  have hi := Nat.card_le_card_of_injective (AddSubgroup.inclusion (radical_lower D))
    (AddSubgroup.inclusion_injective _)
  rw [D.size,h] at hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hi

lemma saturate (D : DescentData3 V A r) (h : D.kummer.ker = D.ct.ker)
    (a : A) (k : ℕ) (ha : (3 : ℕ)^k • a = 0) : (3 : ℕ) • a = 0 := by
  induction k with
  | zero => simp at ha; simp [ha]
  | succ k ih =>
    rw [pow_succ, mul_smul] at ha
    by_cases e : k = 0
    · simpa [e] using ha
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
    have ht : (3 : ℕ) • (3 • ((3 : ℕ)^l • a)) = 0 := by
      rw [← mul_smul, ← mul_smul]
      rw [← mul_smul, pow_succ] at ha
      convert ha using 2
      ring
    obtain ⟨v,hv⟩ := (D.image _).mpr ht
    have hct : v ∈ D.ct.ker := D.vanishes _ _ hv
    rw [← h] at hct
    apply ih
    rw [pow_succ', mul_smul, ← hv]
    exact hct

theorem primary_eq_three (D : DescentData3 V A r) (h : D.kummer.ker = D.ct.ker) :
    primaryComponent A 3 = killed A := by
  ext a
  rw [mem_primaryComponent]
  constructor
  · rintro ⟨k,hk⟩
    exact saturate D h a k hk
  · intro he
    exact ⟨1, by rw [pow_one]; exact he⟩

lemma card_kummer (D : DescentData3 V A r) :
    Nat.card V = Nat.card (killed A) * 3^r := by
  rw [D.kummer.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange D.kummer).toEquiv, D.size,
    range_three D]

lemma elementary_three (B : Type) [AddCommGroup B] [Finite B] (d : ℕ)
    (ht : ∀ b : B, (3 : ℕ) • b = 0) (hc : Nat.card B = 3^d) :
    Nonempty (B ≃+ (Fin d → ZMod 3)) := by
  let _ := AddCommGroup.zmodModule ht
  let _ := Fintype.ofFinite B
  have he : Module.finrank (ZMod 3) B = d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 3)) hc
  subst d
  exact ⟨(Module.finBasis (ZMod 3) B).equivFun.toAddEquiv⟩

theorem primary_model [Finite A] (D : DescentData3 V A r) {t : ℕ}
    (h : D.kummer.ker = D.ct.ker) (hc : Nat.card V = 3^(2*t+r)) :
    Nonempty (↥(primaryComponent A 3) ≃+ (Fin (2*t) → ZMod 3)) := by
  rw [primary_eq_three D h]
  apply elementary_three
  · intro a
    apply Subtype.ext
    exact a.property
  · rw [card_kummer D, pow_add] at hc
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3^r) hc

end CubicTwistsAndSumOfTwoCubes
