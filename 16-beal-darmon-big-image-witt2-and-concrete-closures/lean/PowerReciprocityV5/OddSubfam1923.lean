import PowerReciprocityV3.OddHilbert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

namespace TripleRepresentative
open OddHilbert

def chart (p q r s : ℕ) : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x^p - (2:ℕ)*y^p = q*z^p →
    IsUnit (y : ZMod (p*p)) ∧ IsUnit (z : ZMod (p*p)) ∧
    (x ≡ 0 [ZMOD ↑p] ∨ x ≡ y*r [ZMOD ↑p] ∨ x ≡ y*s [ZMOD ↑p])

theorem liftChart {p q r s : ℕ} (hp : p.Prime) (hq : q ≡ 2 [MOD p*p])
    (hg : guard p 2 2)
    (hs : ∀ i ∈ List.range (p*p), wild p 2 2 i 1 →
      i % p = 0 ∨ i % p = r ∨ i % p = s) : chart p q r s := by
  have gt : guard p 2 q := by
    intro i hi
    obtain ⟨h₀,h₁,h₂⟩ := hg i hi
    exact ⟨h₀,fun e => h₁ ((hq.mul_right _).symm.trans e),h₂⟩
  intro x y z hxy he
  obtain ⟨hy,hz,i,hi,hw,hx⟩ := integral_normalize hp gt hxy he
  have hq' := Int.natCast_modEq_iff.mpr (hq.pow (p-1))
  rw [Nat.cast_pow,Nat.cast_pow] at hq'
  have hm := hx.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right p p))
  have hm' : x ≡ y * ↑(i % p) [ZMOD ↑p] :=
    hm.trans ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p).symm).mul_left y)
  refine ⟨hy,hz,?_⟩
  rcases hs i (List.mem_range.mpr hi) (Eq.trans hw hq') with e | e | e
  · left
    simpa only [e,Nat.cast_zero,mul_zero] using hm'
  · exact Or.inr (Or.inl (e ▸ hm'))
  · exact Or.inr (Or.inr (e ▸ hm'))

theorem nineteen {q : ℕ} (hq : q ≡ 2 [MOD 361]) : chart 19 q 3 6 :=
  liftChart (by decide) hq (by decide +kernel) (by decide +kernel)

theorem twentyThree {q : ℕ} (hq : q ≡ 2 [MOD 529]) : chart 23 q 16 22 :=
  liftChart (by decide) hq (by decide +kernel) (by decide +kernel)

def disjoint (p : ℕ) (e : Entry) (rhs : List ℕ) : Prop :=
  e.q.Prime ∧ e.q ≡ 2 [MOD p*p] ∧ e.t ^ p % e.q = 2 % e.q ∧
    (∀ u : ℕ, u^p % e.q = 2 % e.q → u % e.q = e.t) ∧
    (∀ m, fieldLog p e m ↔ m = e.E) ∧ ∀ m ∈ rhs, ¬fieldLog p e m

theorem separate {p : ℕ} {e : Entry} {rhs : List ℕ}
    (hp : p.Prime) (hq : e.q.Prime) (hc : e.q ≡ 2 [MOD p*p]) (hu : p.Coprime (e.q-1))
    (hi : indicesOK p) (hv : valid p 2 e) (hne : e.E ∉ rhs) : disjoint p e rhs := by
  have hf := fieldLog_iff hp hi hv hq
  refine ⟨hq,hc,hv.2.2.2.1,fun _ => leftRoot hp hq hv hu,hf,?_⟩
  intro m hm he
  exact hne ((hf m).mp he ▸ hm)

theorem atNineteen : disjoint 19 ⟨12637,92,18,10,0⟩ [0,14,15] := by
  refine separate (by decide) (by change Nat.Prime 12637; norm_num) ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem atTwentyThree : disjoint 23 ⟨515777,368721,11,5,0⟩ [0,12,20] := by
  refine separate (by decide) (by change Nat.Prime 515777; norm_num) ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

#print axioms liftChart
#print axioms nineteen
#print axioms twentyThree
#print axioms separate
#print axioms atNineteen
#print axioms atTwentyThree
end TripleRepresentative
