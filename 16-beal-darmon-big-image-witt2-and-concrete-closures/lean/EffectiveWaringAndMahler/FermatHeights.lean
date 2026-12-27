import Mathlib
import EffectiveWaringAndMahler.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.FermatHeights

/-- Degree of the adjoint twist for a smooth degree k hypersurface in
projective m-space, computed in the integers. -/
def canonicalTwist (m k : ℕ) : ℤ := (k:ℤ)-m-1

theorem generalTypeRange (m k : ℕ) : 0 < canonicalTwist m k ↔ m+2 ≤ k := by
  unfold canonicalTwist
  omega

theorem zeroTwist (m : ℕ) : canonicalTwist m (m+1) = 0 := by
  unfold canonicalTwist
  omega

theorem rootRestriction {m k y : ℕ} (x : Fin m → ℕ) (hk : 0 < k)
    (hs : (∑ i, x i^k) = y^k) (i : Fin m) : x i ≤ y := by
  have h : x i^k ≤ y^k := hs ▸ Finset.single_le_sum
    (f := fun j => x j ^ k) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  by_contra! hn
  exact (pow_lt_pow_left₀ hn (Nat.zero_le y) hk.ne').not_ge h

theorem contactBound {m k y q : ℕ} (x : Fin m → ℕ) (hk : 0 < k)
    (hs : (∑ i, x i^k) = y^k) (hy : 0 < y) (hx : ∀ i, 0 < x i)
    (hq : q ∣ UniqueFactorizationMonoid.radical ((y * ∏ i, x i)^k)) :
    q ≤ y^(m+1) := by
  rw [UniqueFactorizationMonoid.radical_pow _ hk.ne'] at hq
  have hprod : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  have hl : ∏ i, x i ≤ ∏ _ : Fin m, y :=
    Finset.prod_le_prod (fun i _ => rootRestriction x hk hs i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hl
  rw [pow_succ']
  exact (Nat.le_of_dvd (Nat.mul_pos hy hprod)
    (hq.trans UniqueFactorizationMonoid.radical_dvd_self)).trans (Nat.mul_le_mul_left y hl)

variable {P Z : Type*}

/-- Arithmetic identifications on the hyperplane model over the rationals.
Primitivity is needed when establishing the two exact height identities. -/
structure PowerPoint (X : Interfaces.PairPresentation P Z) (p : P)
    (m k y : ℕ) (x : Fin m → ℕ) : Prop where
  overBase : X.degree p = 1
  fieldDegree : X.absoluteDegree p = 1
  rationalDisc : X.discriminant p = 1
  adjointHeight : X.adjoint p = k*Real.log y
  embeddingHeight : X.reference p = k*Real.log y
  contacts : X.contactNormProduct p ∣ UniqueFactorizationMonoid.radical ((y * ∏ i, x i)^k)

theorem supportCost {X : Interfaces.PairPresentation P Z} {p : P} {m k y : ℕ} {x : Fin m → ℕ}
    (g : PowerPoint X p m k y x) (hk : 0 < k) (hy : 0 < y) (hx : ∀ i, 0 < x i)
    (hs : (∑ i, x i^k) = y^k) :
    Interfaces.ramifiedCost X p ≤ ((m:ℝ)+1)*Real.log y := by
  have ht := contactBound x hk hs hy hx g.contacts
  have hq := (X.positive p).2.2.2
  have hl := Real.log_le_log (by exact_mod_cast hq : (0:ℝ) < X.contactNormProduct p)
    (by exact_mod_cast ht : (X.contactNormProduct p:ℝ) ≤ (y:ℝ)^(m+1))
  simp only [Interfaces.ramifiedCost,g.rationalDisc,g.fieldDegree,Nat.cast_one,Real.log_one,
    zero_add,div_one]
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hl
  exact hl

def tolerance (k : ℕ) : ℚ := 1/(2*k:ℚ)

theorem halfUnit {k : ℕ} (hk : 0 < k) (L : ℝ) :
    2*(tolerance k : ℝ)*(k*L) = L := by
  unfold tolerance
  push_cast
  field_simp

theorem ceilingOffClosed {X : Interfaces.PairPresentation P Z} (A : Interfaces.VojtaA X)
    {m k : ℕ} (hk : m+2 ≤ k) :
    let zc := A.compute 1 (tolerance k)
    X.closedSet zc.1 ≠ Set.univ ∧ X.boundary ⊆ X.closedSet zc.1 ∧
    ∀ (p : P) (y : ℕ) (x : Fin m → ℕ), PowerPoint X p m k y x →
      0 < y → (∀ i, 0 < x i) → (∑ i, x i^k) = y^k → p ∉ X.closedSet zc.1 →
      (2*((k:ℝ)-m-1)-1)*Real.log y ≤ 2*zc.2 := by
  have hp : 0 < k := by omega
  obtain ⟨_,hz,hb,hi⟩ := A.ordinary 1 (tolerance k) le_rfl (by unfold tolerance; positivity)
  refine ⟨hz,hb,?_⟩
  intro p y x g hy hx hs ho
  have he := hi p g.overBase.le ho
  rw [g.adjointHeight,g.embeddingHeight,Int.cast_natCast] at he
  linarith only [he,supportCost g hp hy hx hs,halfUnit hp (Real.log y)]

theorem physicalBox {m k y C : ℕ} (hk : m+2 ≤ k) (hy : 0 < y)
    (h : (2*((k:ℝ)-m-1)-1)*Real.log y ≤ 2*C) :
    (y:ℝ) ≤ Real.exp (2*C) := by
  have hc : (1:ℝ) ≤ 2*((k:ℝ)-m-1)-1 := by
    have hh : (m:ℝ)+2 ≤ k := by exact_mod_cast hk
    linarith
  have hb := (le_mul_of_one_le_left (Real.log_natCast_nonneg y) hc).trans h
  exact (Real.log_le_iff_le_exp (by positivity)).mp hb

/-- The uniform coefficient needed for a global many-term estimate. -/
theorem manyTermRange {m : ℕ} {k c e L R B : ℝ}
    (he : 0 ≤ c+e) (hk : (c+e)*(m+1) < k)
    (h : k*L ≤ (c+e)*R+B) (hs : R ≤ (m+1)*L) :
    L ≤ B/(k-(c+e)*(m+1)) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hs he]

theorem geometricAlternative {L : Type*} {Y : L → Type*} {E : ∀ l, Set (Y l)}
    (C : Interfaces.LangCi Y E) (l : L) {S : Set (Y l)} (h : S.Infinite) :
    (S ∩ E l).Infinite := by
  have ht := h.sdiff (C.eachField l)
  exact ht.mono (by intro x hx; exact ⟨hx.1, Classical.byContradiction hx.2⟩)

end EffectiveWaringAndMahler.FermatHeights

#print axioms EffectiveWaringAndMahler.FermatHeights.generalTypeRange
#print axioms EffectiveWaringAndMahler.FermatHeights.zeroTwist
#print axioms EffectiveWaringAndMahler.FermatHeights.rootRestriction
#print axioms EffectiveWaringAndMahler.FermatHeights.contactBound
#print axioms EffectiveWaringAndMahler.FermatHeights.supportCost
#print axioms EffectiveWaringAndMahler.FermatHeights.halfUnit
#print axioms EffectiveWaringAndMahler.FermatHeights.ceilingOffClosed
#print axioms EffectiveWaringAndMahler.FermatHeights.physicalBox
#print axioms EffectiveWaringAndMahler.FermatHeights.manyTermRange
#print axioms EffectiveWaringAndMahler.FermatHeights.geometricAlternative
