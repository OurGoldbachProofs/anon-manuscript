module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseGcdSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k s t x y z : ℕ}

theorem normalize (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cx : x.Coprime t) (cy : y.Coprime s) (cz : z.Coprime s)
    (h : Balance k s t x y z) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a.Coprime b ∧
      x = a*b*d ∧ y = a*c*d ∧ z = b*c*d ∧ Surface k s t a b c d := by
  obtain ⟨a,b,g,ha,hb,hg,co,rfl,rfl⟩ := reducedPair hy hz
  have e := reducedBalance hg h
  have da := firstDivides co cy e
  have db := firstDivides (k:=k) (x:=x) (t:=t) co.symm cz (by nlinarith only [e])
  obtain ⟨d,rfl⟩ := co.mul_dvd_of_dvd_of_dvd da db
  have hd := positiveFactor hx
  obtain ⟨c,rfl⟩ := scaleDivides ha hb cx e
  have hc := positiveFactor hg
  have ea : d*c*a = a*c*d := by ring
  have eb : d*c*b = b*c*d := by ring
  rw [ea,eb] at h
  exact ⟨a,b,c,d,ha,hb,hc,hd,co,rfl,ea,eb,(project ha hb hc hd).mpr h⟩

theorem recoverPair {a b c d : ℕ} (co : a.Coprime b) :
    Nat.gcd (a*c*d) (b*c*d) = c*d := by
  rw [Nat.gcd_mul_right,Nat.gcd_mul_right,co.gcd_eq_one,one_mul]

theorem uniqueFactors {a b c d A B C D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ab : a.Coprime b) (AB : A.Coprime B)
    (x : a*b*d = A*B*D) (y : a*c*d = A*C*D) (z : b*c*d = B*C*D) :
    a = A ∧ b = B ∧ c = C ∧ d = D := by
  have g := recoverPair (c:=c) (d:=d) ab
  rw [y,z,recoverPair AB] at g
  rw [mul_assoc,mul_assoc,g] at y z
  have aA := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hc hd) y
  have bB := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hc hd) z
  subst A B
  have dD := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb) x
  subst D
  exact ⟨rfl,rfl,(Nat.eq_of_mul_eq_mul_right hd g).symm,rfl⟩

end Ese
