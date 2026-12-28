module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCertificates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Rows A through G are (14a–c), (15a–d) in order. All use arbitrary k. -/

@[expose] public section

namespace Ese

theorem rowA {k m r : ℕ} (a b f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (t : k*a*b*f-1 ∣ m) (g : k*a*b*f-1 ∣ a+r*b) (hf : 0 < f) :
    Covered k m r := by
  intro n hn h
  exact linearA hn ha hb hf (( (h.mul_right b).add_left a).dvd_iff t |>.mpr g)

theorem rowB {k m r : ℕ} (a b f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (t : k*a*b ∣ m) (g : k*a*b ∣ r+f) (e : f ∣ a+b) :
    Covered k m r := by
  intro n hn h
  exact rosatiII hn ha hb e (((h.add_right f).dvd_iff t).mpr g)

theorem rowC {k m r : ℕ} (a b f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (t : k*a*b*f ∣ m) (g : k*a*b*f ∣ r+f+k*a*a*b)  :
    Covered k m r := by
  intro n hn h
  exact linearC hn ha hb ((((h.add_right f).add_right (k*a*a*b)).dvd_iff t).mpr g)

theorem rowD {k m r : ℕ} (a b f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (t : k*a*b ∣ m) (g : k*a*b ∣ r*f+1) (e : f ∣ a+b) :
    Covered k m r := by
  intro n hn h
  exact rosatiI hn ha hb e ((((h.mul_right f).add_right 1).dvd_iff t).mpr g)

theorem rowE {k m r : ℕ} (a b f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (t : k*a*b ∣ m) (g : k*a*b ∣ r+f) (u : f ∣ m) (v : f ∣ r*a+b) :
    Covered k m r := by
  intro n hn h
  exact linearB hn ha hb (((h.add_right f).dvd_iff t).mpr g) ((((h.mul_right a).add_right b).dvd_iff u).mpr v)

theorem rowF {k m r : ℕ} (a b f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (t : k*a*b ∣ m) (g : k*a*b ∣ r+f) (e : f ∣ k*a*a*b+1) :
    Covered k m r := by
  intro n hn h
  exact divisorI hn ha hb (((h.add_right f).dvd_iff t).mpr g) e

theorem rowG {k m r : ℕ} (a b f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (t : k*a*b ∣ m) (g : k*a*b ∣ r+f) (e : f.Coprime (k*a*b)) (u : f ∣ m) (v : f ∣ r^2+k*a*a*b) :
    Covered k m r := by
  intro n hn h
  exact quadraticI hn ha hb e (((h.add_right f).dvd_iff t).mpr g) ((((h.pow 2).add_right (k*a*a*b)).dvd_iff u).mpr v)

end Ese
