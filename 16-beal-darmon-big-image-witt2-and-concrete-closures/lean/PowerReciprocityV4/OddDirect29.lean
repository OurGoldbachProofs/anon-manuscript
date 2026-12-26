import PowerReciprocityV3.OddHilbert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

namespace NegativeUnitComparison
open OddHilbert

/-- The representative is (-1,1), of norm -3. -/
def minusChart (p q : ℕ) : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x^p - (2:ℕ)*y^p = q*z^p →
    IsUnit (y : ZMod (p*p)) ∧ IsUnit (z : ZMod (p*p)) ∧ (p : ℤ) ∣ x+y

theorem ofChart {p q : ℕ} (hp : p.Prime) (hg : guard p 2 q)
    (hc : ∀ i ∈ List.range (p*p), wild p 2 q i 1 → p ∣ i+1) : minusChart p q := by
  intro x y z hxy he
  obtain ⟨hy,hz,i,hi,hw,h⟩ := integral_normalize hp hg hxy he
  have hd := Int.natCast_dvd_natCast.mpr (hc i (List.mem_range.mpr hi) hw)
  push_cast at hd
  have ht := h.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right p p))
  refine ⟨hy,hz,?_⟩
  have hl := dvd_add ht.symm.dvd (dvd_mul_of_dvd_right hd y)
  rw [mul_add,mul_one,← add_assoc,sub_add_cancel] at hl
  exact hl

def obstruction (p : ℕ) (a b : Entry) : Prop :=
  p.Prime ∧ a.q.Prime ∧ minusChart p a.q ∧ norm p 2 (-1) 1 = -3 ∧
    b.q = 3 ∧ b.t = 2 ∧ a.t^p % a.q = 2 % a.q ∧
    (∀ u : ℕ, u^p % a.q = 2 % a.q → u % a.q = a.t) ∧
    (∀ m, fieldLog p a m ↔ m = a.E) ∧ (∀ m, fieldLog p b m ↔ m = b.E) ∧
    ¬ ∃ m, fieldLog p a m ∧ fieldLog p b m

theorem mismatch {p : ℕ} {a b : Entry} (hp : p.Prime) (hq : a.q.Prime)
    (hc : minusChart p a.q) (hn : norm p 2 (-1) 1 = -3)
    (h₃ : b.q = 3) (ht : b.t = 2) (hu : p.Coprime (a.q-1))
    (hi : indicesOK p) (ha : valid p 2 a) (hb : valid p 2 b)
    (hne : a.E ≠ b.E) : obstruction p a b := by
  have fa := fieldLog_iff hp hi ha hq
  have fb := fieldLog_iff hp hi hb (by rw [h₃]; decide)
  refine ⟨hp,hq,hc,hn,h₃,ht,ha.2.2.2.1,fun _ => leftRoot hp hq ha hu,fa,fb,?_⟩
  rintro ⟨m,hm,hm'⟩
  exact hne (((fa m).mp hm).symm.trans ((fb m).mp hm'))

#print axioms ofChart
#print axioms mismatch

def left29 : Entry := ⟨1967533,1515039,2,2,0⟩
def right29 : Entry := ⟨3,2,28,22,0⟩

theorem tapeLeft29 : valid 29 2 left29 := by decide +kernel

theorem tapeRight29 : valid 29 2 right29 := by decide +kernel

theorem direct29 : obstruction 29 left29 right29 := by
  refine mismatch (by decide) (by norm_num [left29]) ?_ (by decide) rfl rfl
    (by decide) (by decide +kernel) tapeLeft29 tapeRight29 (by decide)
  exact ofChart (by decide) (by decide +kernel) (by decide +kernel)

#print axioms tapeLeft29
#print axioms tapeRight29
#print axioms direct29

def left31 : Entry := ⟨24551,4840,2,9,0⟩
def right31 : Entry := ⟨3,2,30,24,0⟩

theorem tapeLeft31 : valid 31 2 left31 := by decide +kernel

theorem tapeRight31 : valid 31 2 right31 := by decide +kernel

theorem direct31 : obstruction 31 left31 right31 := by
  refine mismatch (by decide) (by norm_num [left31]) ?_ (by decide) rfl rfl
    (by decide) (by decide +kernel) tapeLeft31 tapeRight31 (by decide)
  exact ofChart (by decide) (by decide +kernel) (by decide +kernel)

#print axioms tapeLeft31
#print axioms tapeRight31
#print axioms direct31
end NegativeUnitComparison
