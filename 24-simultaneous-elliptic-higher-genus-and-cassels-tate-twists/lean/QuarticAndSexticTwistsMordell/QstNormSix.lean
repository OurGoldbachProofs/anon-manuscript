module
public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma sixFactor (x y : ℤ) (hx : x ≠ 0) (hd : x ∣ y^2-6) :
    ∃ a b : ℤ, (a^2 - 6*b^2 = x ∨ a^2 - 6*b^2 = -x) ∧ x ∣ a - b*y := by
  induction x using (measure Int.natAbs).wf.induction generalizing y with
  | h x ih =>
    have h2 (he : x = 2 ∨ x = -2) : 2 ∣ y := by
      have h : (2:ℤ) ∣ y^2-6 := dvd_trans (by omega) hd
      have hp : Prime (2:ℤ) := by norm_num
      exact hp.dvd_of_dvd_pow (show (2:ℤ) ∣ y^2 by omega)
    by_cases small : |x| ≤ 2
    · rw [abs_le] at small
      rcases (show x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 by omega) with h|h|h
      · exact ⟨1,0, by rw [h]; decide, by simp [h]⟩
      · exact ⟨1,0, by rw [h]; decide, by simp [h]⟩
      · have hv := h2 h
        rcases h with rfl|rfl
        · exact ⟨2,1,by decide,by omega⟩
        · exact ⟨2,1,by decide,by simpa using (show (2:ℤ) ∣ 2-y by omega)⟩
    let r := y % x
    have hr : 0 ≤ r := Int.emod_nonneg y hx
    have hr' : r < |x| := Int.emod_lt_abs y hx
    have hey : y = r + x*(y/x) := (Int.emod_add_mul_ediv y x).symm
    have hs : x ∣ r^2-6 := by
      obtain ⟨q,hq⟩ := hd
      exact ⟨q - (y/x)*(y+r),by linear_combination hq - (y+r)*hey⟩
    obtain ⟨s,hs⟩ := hs
    have hne : s ≠ 0 := by
      rintro rfl
      rcases le_or_gt r 2 with h|h <;> nlinarith
    have hlt : Int.natAbs s < Int.natAbs x := by
      have hh : |s| < |x| := by
        apply lt_of_mul_lt_mul_left _ (abs_nonneg x)
        rw [← abs_mul, ← hs, ← sq, abs_lt]
        constructor <;> nlinarith [sq_abs x, sq_nonneg r, show 3 ≤ |x| by omega]
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hh
      exact_mod_cast hh
    obtain ⟨c,d,hc,b,hb⟩ := ih s hlt r hne ⟨x,by rw [hs,mul_comm]⟩
    have hh : c = d*r + s*b := by linarith
    rw [hh] at hc
    let a := r*b + x*d
    have hid : s*(a^2 - 6*b^2) = x*((d*r+s*b)^2 - 6*d^2) := by
      unfold a
      linear_combination (s*b^2-x*d^2)*hs
    refine ⟨a,b,?_,d-b*(y/x),?_⟩
    · rcases hc with hc|hc
      · exact Or.inl (mul_left_cancel₀ hne (by rw [hid,hc,mul_comm]))
      · exact Or.inr (mul_left_cancel₀ hne (by rw [hid,hc]; ring))
    · unfold a
      linear_combination -b*hey

def realCube (a b : ℤ) : ℤ := a^3 + 18*a*b^2
def imagCube (a b : ℤ) : ℤ := 3*a^2*b + 6*b^3

lemma sixCubeNorm {a b x : ℤ} (h : a^2-6*b^2 = x ∨ a^2-6*b^2 = -x) :
    realCube a b ^2 - 6*imagCube a b ^2 = x^3 ∨
    realCube a b ^2 - 6*imagCube a b ^2 = -(x^3) := by
  have he : realCube a b ^2 - 6*imagCube a b ^2 = (a^2-6*b^2)^3 := by
    unfold realCube imagCube; ring
  rw [he]
  rcases h with h|h
  · exact Or.inl (congrArg (fun z => z^3) h)
  · right; rw [h]; ring

lemma sixProduct {x y a b n : ℤ} (he : y^2 = x^3+24) (hn : 2*a-y*b = x*n) :
    4*(2*realCube a b - y*imagCube a b) = x^3 * (n^3 - 6*a*b^2 + y*b^3) := by
  have hh : (2*a-y*b)^3 = x^3*n^3 := by rw [hn,mul_pow]
  unfold realCube imagCube
  linear_combination hh + (y*b^3-6*a*b^2)*he

lemma sixParity {x y : ℤ} (he : y^2 = x^3 + 24) :
    (x % 2 = 0 ∧ y % 4 = 0) ∨ (x % 4 = 1 ∧ y % 2 = 1) := by
  have h : y^2 % 8 = (x^3 + 24) % 8 := by rw [he]
  have powem (z : ℤ) (i : ℕ) : z^i % 8 = (z%8)^i % 8 :=
    (show z ≡ z%8 [ZMOD 8] from (Int.emod_emod z 8).symm).pow i
  rw [powem,Int.add_emod,powem x] at h
  have hx := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
  have hy := Int.emod_lt_of_pos y (by decide : (0:ℤ) < 8)
  have hx' := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have hy' := Int.emod_nonneg y (by decide : (8:ℤ) ≠ 0)
  have hh : ∀ a b : Fin 8, (b.val:ℤ)^2 % 8 = ((a.val:ℤ)^3 % 8 + 24%8)%8 →
      (a.val % 2 = 0 ∧ b.val % 4 = 0) ∨ (a.val % 4 = 1 ∧ b.val % 2 = 1) := by decide +kernel
  have ht := hh ⟨(x%8).toNat,by omega⟩ ⟨(y%8).toNat,by omega⟩
  dsimp only at ht
  rw [Int.toNat_of_nonneg hx', Int.toNat_of_nonneg hy'] at ht
  specialize ht h
  omega

lemma sixDivisible {x y : ℤ} (hx : x ≠ 0) (he : y^2 = x^3+24) :
    ∃ a b : ℤ, (a^2-6*b^2 = x ∨ a^2-6*b^2 = -x) ∧
      x^3 ∣ 2*realCube a b - y*imagCube a b ∧ x^3 ∣ y*realCube a b - 12*imagCube a b := by
  rcases sixParity he with ⟨hx',hy⟩ | ⟨hx',hy⟩
  · obtain ⟨u,hu⟩ : 4 ∣ y := by omega
    obtain ⟨s,hs⟩ : 2 ∣ x := by omega
    obtain ⟨a,b,hn,m,hm⟩ := sixFactor x (2*u) hx ⟨s^2,by
      rw [hu,hs] at he
      rw [hs]
      apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
      linear_combination he⟩
    have ha : 2 ∣ a := ⟨u*b+s*m,by rw [hs] at hm; linear_combination hm⟩
    obtain ⟨q,hq⟩ := ha
    have hh := sixProduct (a:=a) (b:=b) (n:=2*m) he (by rw [hu]; linear_combination 2*hm)
    have ht : x^3 ∣ 2*realCube a b - y*imagCube a b := by
      refine ⟨2*m^3 - 3*q*b^2 + u*b^3,?_⟩
      apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
      rw [hh,hq,hu]
      ring
    refine ⟨a,b,hn,ht,?_⟩
    obtain ⟨t,ht⟩ := ht
    refine ⟨2*u*t + (6*q^2*b+3*b^3),?_⟩
    rw [hu] at he ht ⊢
    rw [hq] at ht ⊢
    unfold realCube imagCube at *
    linear_combination 2*u*ht + (6*q^2*b+3*b^3)*he
  · obtain ⟨r,hr⟩ : 2 ∣ y+x := by omega
    obtain ⟨s,hs⟩ : 4 ∣ x^2+2*y+x := by
      obtain ⟨q,hq⟩ : 4 ∣ x-1 := by omega
      exact ⟨x*q + (x+y)/2, by
        have hz : x+y = (x+y)/2*2 := by omega
        linear_combination x*hq + 2*hz⟩
    obtain ⟨a,b,hn,m,hm⟩ := sixFactor x r hx ⟨s,by
      apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
      linear_combination he + x*hs - (y+x+2*r)*hr⟩
    have hh := sixProduct (a:=a) (b:=b) (n:=2*m+b) he (by linear_combination 2*hm - b*hr)
    have ho : IsCoprime (x^3) (2:ℤ) := (show IsCoprime x (2:ℤ) from
      ⟨1, -(x/2),by omega⟩).pow_left
    have ht := (ho.pow_right (n:=2)).dvd_of_dvd_mul_left
      (show x^3 ∣ 2^2 * (2*realCube a b-y*imagCube a b) from ⟨_,hh⟩)
    refine ⟨a,b,hn,ht,ho.dvd_of_dvd_mul_left ?_⟩
    obtain ⟨t,ht⟩ := ht
    exact ⟨y*t+imagCube a b,by linear_combination y*ht + imagCube a b * he⟩

end QuarticAndSexticTwistsMordell
