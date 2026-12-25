import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerSumCert

/-- The prime-power multiplier goes entirely to one coprime factor.
This does not require the remaining kth root to be prime to p. -/
theorem split_prime_power {p a n d z k : ℕ} (hp : p.Prime)
    (hnd : n.Coprime d) (he : n * d = p ^ a * z ^ k) :
    ∃ m w : ℕ, (m = 1 ∨ m = p ^ a) ∧ n = m * w ^ k := by
  have hr {s t : ℕ} (hc : s.Coprime t) (h : s * t = z ^ k) : ∃ w : ℕ, s = w ^ k :=
    exists_eq_pow_of_mul_eq_pow
      (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hc)) h
  have hd : p ^ a ∣ n * d := ⟨_, he⟩
  have h0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases hpn : p ∣ n
  · have hpd : ¬p ∣ d := fun h => hp.not_dvd_one
      (hnd.gcd_eq_one ▸ Nat.dvd_gcd hpn h)
    obtain ⟨r, hnr⟩ := ((hp.coprime_iff_not_dvd.mpr hpd).pow_left a).dvd_of_dvd_mul_right hd
    rw [hnr, mul_assoc] at he
    obtain ⟨w, hw⟩ := hr (hnd.of_dvd_left (hnr.symm ▸ dvd_mul_left r (p ^ a)))
      (mul_left_cancel₀ h0 he)
    exact ⟨p ^ a, w, Or.inr rfl, hnr.trans (congrArg _ hw)⟩
  · obtain ⟨r, hdr⟩ := ((hp.coprime_iff_not_dvd.mpr hpn).pow_left a).dvd_of_dvd_mul_left hd
    rw [hdr, mul_left_comm] at he
    obtain ⟨w, hw⟩ := hr (hnd.of_dvd_right (hdr.symm ▸ dvd_mul_left r (p ^ a)))
      (mul_left_cancel₀ h0 he)
    exact ⟨1, w, Or.inl rfl, by simpa using hw⟩

/-- Only the first power of the ramified rational prime 2 can occur. -/
theorem odd_part {x y : ℕ} (hxy : x.Coprime y) :
    ∃ t n : ℕ, (t = 1 ∨ t = 2) ∧ t * n = x ^ 2 + y ^ 2 ∧ n.Coprime 2 := by
  have hr (a : ℕ) : a ^ 2 % 4 = a % 2 := by exact_mod_cast (Int.sq_emod_four a)
  have h : ¬(2 ∣ x ∧ 2 ∣ y) := fun h => Nat.prime_two.not_dvd_one
    (hxy.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
  by_cases he : 2 ∣ x ^ 2 + y ^ 2
  · obtain ⟨n, hn⟩ := he
    refine ⟨2, n, Or.inr rfl, hn.symm, (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm⟩
    have := hr x
    have := hr y
    omega
  · exact ⟨1, _, Or.inl rfl, one_mul _, (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm⟩

/-- The inert multiplier r travels with the difference of the squares. -/
theorem norm_shape {x y p a z k r : ℕ} (hxy : x.Coprime y) (hyx : y ≤ x)
    (hp : p.Prime) (hr0 : r ≠ 0) (hr : r.Coprime (x ^ 2 + y ^ 2)) (hk : k ≠ 0)
    (he : x ^ 4 - y ^ 4 = r * (p ^ a * z ^ k)) :
    ∃ m w : ℕ, (m = 1 ∨ m = 2 ∨ m = p ^ a ∨ m = 2 * p ^ a) ∧
      x ^ 2 + y ^ 2 = m * w ^ k ∧ w.Coprime (2 * x) := by
  obtain ⟨t, n, ht, htn, ho⟩ := odd_part hxy
  have hdn : n ∣ x ^ 2 + y ^ 2 := ⟨t, by rw [mul_comm, htn]⟩
  have hnx : n.Coprime (x ^ 2) := Nat.Coprime.of_dvd_left hdn
    (Nat.coprime_self_add_left.mpr ((hxy.symm.pow_left 2).pow_right 2))
  have hnd : n.Coprime (x ^ 2 - y ^ 2) := by
    have hsum : n.Coprime (2 * x ^ 2) := ho.mul_right hnx
    have hle : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hyx _
    rw [show 2 * x ^ 2 = (x ^ 2 - y ^ 2) + t * n by omega] at hsum
    exact (Nat.coprime_add_mul_right_right _ _ _).mp hsum
  have hnt : n.Coprime t := ht.elim (fun h => by simp [h]) (fun h => h.symm ▸ ho)
  have he' : n * (t * (x ^ 2 - y ^ 2)) = r * (p ^ a * z ^ k) := by
    rw [mul_left_comm, ← mul_assoc, htn, ← he, ← Nat.sq_sub_sq, ← pow_mul, ← pow_mul]
  obtain ⟨d, hd⟩ := (hr.of_dvd_right hdn).dvd_of_dvd_mul_left
    (show r ∣ n * (t * (x ^ 2 - y ^ 2)) from ⟨_, he'⟩)
  rw [hd, mul_left_comm] at he'
  obtain ⟨m, w, hm, hw⟩ := split_prime_power hp
    ((hnt.mul_right hnd).of_dvd_right (hd.symm ▸ dvd_mul_left d r)) (mul_left_cancel₀ hr0 he')
  have hdw : w ∣ n := hw.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ hk) m
  refine ⟨t * m, w, ?_, ?_, Nat.Coprime.of_dvd_left hdw
    (ho.mul_right ((Nat.coprime_pow_right_iff (by decide : 0 < 2) n x).mp hnx))⟩
  · rcases ht with rfl | rfl <;> rcases hm with rfl | rfl <;> simp
  · rw [← htn, hw, mul_assoc]

local notation "GI" => GaussianInt

theorem gaussian_split {u : GI} {m w x k : ℕ} (hk : k ≠ 0)
    (hn : u.norm = (m : ℤ) * (w : ℤ) ^ k) (htr : u + star u = ↑(2 * x))
    (hw : w.Coprime (2 * x)) (hw0 : w ≠ 0) :
    ∃ α β : GI, u = α * β ^ k ∧ α.norm = m ∧ β.norm = w := by
  have hpow : (w : GI) ^ k ∣ u * star u := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact dvd_mul_left _ _
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self _ hk).trans hpow)
  have hwa : a ∣ (w : GI) := ⟨_, hab⟩
  have hwb : b ∣ (w : GI) := ⟨a, hab.trans (mul_comm _ _)⟩
  have hc : IsRelPrime (w : GI) (u + star u) := by
    rw [htr]
    exact hw.cast.isRelPrime
  have hca : IsRelPrime a (star u) := fun _ hd he =>
    hc (hd.trans hwa) (dvd_add (hd.trans ha) he)
  have hcb : IsRelPrime b u := fun _ hd he =>
    hc (hd.trans hwb) (dvd_add he (hd.trans hb))
  have hs {A B : GI} (h : A ∣ B) : star A ∣ star B := by
    obtain ⟨C, h⟩ := h
    exact ⟨star C, by rw [h, star_mul, mul_comm]⟩
  have hsa : star a ∣ star u := hs ha
  have hsb : star b ∣ u := by simpa using hs hb
  have hstar : (w : GI) = star a * star b := by
    simpa [star_mul, mul_comm] using congrArg star hab
  have h₁ : star a ∣ b :=
    (hca.of_dvd_right hsa).symm.dvd_of_dvd_mul_left (hab ▸ (show star a ∣ (w : GI) from ⟨_, hstar⟩))
  have h₂ : b ∣ star a := (hcb.of_dvd_right hsb).dvd_of_dvd_mul_right (hstar ▸ hwb)
  have hne := Zsqrtd.norm_eq_of_associated (d := -1) (by decide) (associated_of_dvd_dvd h₂ h₁)
  rw [Zsqrtd.norm_conj] at hne
  have hsq := congrArg Zsqrtd.norm hab
  rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, hne] at hsq
  have heq : a.norm = w := by
    have ha0 := GaussianInt.norm_nonneg a
    have hw' : (0 : ℤ) < w := by exact_mod_cast Nat.pos_of_ne_zero hw0
    nlinarith only [hsq, ha0, hw']
  obtain ⟨α, hα⟩ := hca.pow_left.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd hwa k).trans hpow)
  refine ⟨α, a, hα.trans (mul_comm _ _), ?_, heq⟩
  have hm : (a ^ k).norm = a.norm ^ k := map_pow Zsqrtd.normMonoidHom a k
  rw [hα, Zsqrtd.norm_mul, hm, heq, mul_comm] at hn
  exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast hw0 : (w : ℤ) ≠ 0)) hn

/-- Any positive exponent k on the right and an inert multiplier r. -/
theorem general_diagonal {x y p a z k r : ℕ} (hxy : x.Coprime y) (hyx : y ≤ x)
    (hx : 0 < x) (hp : p.Prime) (hr0 : r ≠ 0) (hr : r.Coprime (x ^ 2 + y ^ 2)) (hk : k ≠ 0)
    (he : x ^ 4 - y ^ 4 = r * (p ^ a * z ^ k)) :
    ∃ α β : GI, (⟨x, y⟩ : GI) = α * β ^ k ∧ IsCoprime α.re α.im ∧
      (α.norm = 1 ∨ α.norm = 2 ∨ α.norm = (p : ℤ) ^ a ∨ α.norm = 2 * (p : ℤ) ^ a) ∧
      α.norm * β.norm ^ k = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
  obtain ⟨m, w, hm, hmw, hw⟩ := norm_shape hxy hyx hp hr0 hr hk he
  have hn : (⟨x, y⟩ : GI).norm = (m : ℤ) * (w : ℤ) ^ k := by
    rw [Zsqrtd.norm_def]
    have h : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = m * (w : ℤ) ^ k := by exact_mod_cast hmw
    rw [← h]
    ring
  have htr : (⟨x, y⟩ : GI) + star ⟨x, y⟩ = ↑(2 * x) := by
    ext <;> simp; ring
  have hw0 : w ≠ 0 := by
    intro h
    have hh : 0 < x ^ 2 + y ^ 2 := by positivity
    simp [h, hk] at hmw
    omega
  obtain ⟨α, β, hu, hα, hβ⟩ := gaussian_split hk hn htr hw hw0
  refine ⟨α, β, hu, Zsqrtd.isCoprime_of_dvd_isCoprime hxy.isCoprime ⟨_, hu⟩, ?_, ?_⟩
  · rw [hα]
    exact_mod_cast hm
  · rw [hα, hβ]
    exact_mod_cast hmw.symm


/-- Completeness of the Gaussian parameterization, with units absorbed in α.
Order the two positive inputs to orient the difference. -/
theorem quartic_diagonal {x y p a z : ℕ} (hxy : x.Coprime y) (hyx : y ≤ x)
    (hx : 0 < x) (hp : p.Prime) (he : x ^ 4 - y ^ 4 = p ^ a * z ^ 4) :
    ∃ α β : GI, (⟨x, y⟩ : GI) = α * β ^ 4 ∧ IsCoprime α.re α.im ∧
      (α.norm = 1 ∨ α.norm = 2 ∨ α.norm = (p : ℤ) ^ a ∨ α.norm = 2 * (p : ℤ) ^ a) ∧
      α.norm * β.norm ^ 4 = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
  exact general_diagonal (r := 1) (z := z) hxy hyx hx hp one_ne_zero (by simp)
    (by decide : 4 ≠ 0) (by simpa using he)

def Rotation (u v : GI) : Prop :=
  v = u ∨ v = -u ∨ v = (⟨0, 1⟩ : GI) * u ∨ v = -((⟨0, 1⟩ : GI) * u)

theorem rotate {u : GI} (hu : u ≠ 0) : ∃ v : GI, Rotation u v ∧ 0 < v.re ∧ 0 ≤ v.im := by
  have hz : u.re ≠ 0 ∨ u.im ≠ 0 := by
    by_contra! h
    exact hu (Zsqrtd.ext h.1 h.2)
  by_cases h₁ : 0 < u.re ∧ 0 ≤ u.im
  · exact ⟨u, Or.inl rfl, h₁⟩
  by_cases h₂ : u.re < 0 ∧ u.im ≤ 0
  · exact ⟨-u, Or.inr (Or.inl rfl), by simp; omega⟩
  by_cases h₃ : u.im < 0
  · exact ⟨(⟨0, 1⟩ : GI) * u, Or.inr (Or.inr (Or.inl rfl)), by simp; omega⟩
  · exact ⟨-((⟨0, 1⟩ : GI) * u), Or.inr (Or.inr (Or.inr rfl)), by simp; omega⟩

theorem Rotation.pow_four {u v : GI} (hr : Rotation u v) : v ^ 4 = u ^ 4 := by
  have hi : (⟨0, 1⟩ : GI) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    ext <;> simp [sq]
  rcases hr with rfl | rfl | rfl | rfl
  · rfl
  · exact Even.neg_pow (by decide : Even (4 : ℕ)) _
  · rw [mul_pow, hi, one_mul]
  · rw [Even.neg_pow (by decide : Even (4 : ℕ)), mul_pow, hi, one_mul]

theorem Rotation.norm {u v : GI} (hr : Rotation u v) : v.norm = u.norm := by
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Zsqrtd.norm_mul, Zsqrtd.norm_neg,
    show (⟨0, 1⟩ : GI).norm = 1 by decide]

theorem Rotation.primitive {u v : GI} (hr : Rotation u v)
    (hu : IsCoprime u.re u.im) : IsCoprime v.re v.im := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact hu
  · exact hu.neg_left.neg_right
  · simpa using hu.symm.neg_left
  · simpa using hu.symm.neg_right

theorem Rotation.mul_right {u v : GI} (hr : Rotation u v) (w : GI) :
    Rotation (u * w) (v * w) := by
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Rotation, mul_assoc]

theorem Rotation.coords {u v : GI} (hr : Rotation u v) :
    (v.re.natAbs = u.re.natAbs ∧ v.im.natAbs = u.im.natAbs) ∨
    (v.re.natAbs = u.im.natAbs ∧ v.im.natAbs = u.re.natAbs) := by
  rcases hr with rfl | rfl | rfl | rfl <;> simp

theorem root_bound {x y Q n r : ℕ} (hn : 0 < n)
    (h : n * r ^ 4 = x ^ 2 + y ^ 2) (hx : x ^ 4 ≤ Q) (hy : y ^ 4 ≤ Q) :
    r ≤ Nat.sqrt (2 * (Nat.sqrt Q + 1) / n) := by
  have hx' : x ^ 2 ≤ Nat.sqrt Q := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hx)
  have hy' : y ^ 2 ≤ Nat.sqrt Q := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hy)
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le hn, mul_comm]
  have hr : r ^ 2 ≤ r ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq (r ^ 2)]
    exact Nat.le_mul_self _
  exact (Nat.mul_le_mul_left n hr).trans (by omega)

/-- The two positive-real, nonnegative-imaginary loops and the exact integer
square-root limit suffice, up to swapping the absolute coordinates. -/
theorem quartic_search {x y p a z Q : ℕ} (hxy : x.Coprime y) (hyx : y ≤ x)
    (hx : 0 < x) (hp : p.Prime) (he : x ^ 4 - y ^ 4 = p ^ a * z ^ 4) (hQ : x ^ 4 ≤ Q) :
    ∃ α β : GI, 0 < α.re ∧ 0 ≤ α.im ∧ 0 < β.re ∧ 0 ≤ β.im ∧
      IsCoprime α.re α.im ∧
      (α.norm = 1 ∨ α.norm = 2 ∨ α.norm = (p : ℤ) ^ a ∨ α.norm = 2 * (p : ℤ) ^ a) ∧
      β.norm.natAbs ≤ Nat.sqrt (2 * (Nat.sqrt Q + 1) / α.norm.natAbs) ∧
      let c := α * β ^ 4
      ((c.re.natAbs = x ∧ c.im.natAbs = y) ∨ (c.re.natAbs = y ∧ c.im.natAbs = x)) := by
  obtain ⟨α, β, h, hc, hm, hh⟩ := quartic_diagonal hxy hyx hx hp he
  have hne : (⟨x, y⟩ : GI) ≠ 0 := fun heq =>
    hx.ne' (by simpa using congrArg Zsqrtd.re heq)
  rw [h] at hne
  have hα : α ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hβ : β ≠ 0 := fun h0 => hne (by simp [h0])
  obtain ⟨u, hu, hu₁, hu₂⟩ := rotate hα
  obtain ⟨v, hv, hv₁, hv₂⟩ := rotate hβ
  refine ⟨u, v, hu₁, hu₂, hv₁, hv₂, hu.primitive hc, by rw [hu.norm]; exact hm, ?_, ?_⟩
  · rw [hu.norm, hv.norm]
    have hn : 0 < α.norm.natAbs := Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr hα).ne'
    apply root_bound hn _ hQ ((Nat.pow_le_pow_left hyx _).trans hQ)
    have heq : (α.norm.natAbs : ℤ) * (β.norm.natAbs : ℤ) ^ 4 =
        (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
      rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm, hh]
    exact_mod_cast heq
  · have hr := hu.mul_right (β ^ 4)
    rw [← h, ← hv.pow_four] at hr
    simpa using hr.coords


/-- Split an arbitrary nonzero multiplier across coprime factors.
The part that enters the norm is a unitary divisor, even if the
multiplier shares primes with the root. -/
theorem split_multiplier {n d m z k : ℕ} (hm : m ≠ 0) (hnd : n.Coprime d)
    (he : n * d = m * z ^ k) :
    ∃ a b w : ℕ, m = a * b ∧ a.Coprime b ∧ n = a * w ^ k := by
  obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show m ∣ n * d from ⟨_,he⟩)
  have hc := (hnd.of_dvd_left ha).of_dvd_right hb
  obtain ⟨v,hv⟩ := ha
  obtain ⟨u,hu⟩ := hb
  have hprod : v * u = z ^ k := by
    apply mul_left_cancel₀ hm
    rw [← he, hv, hu, hab]
    ring
  have hcop : v.Coprime u :=
    (hnd.of_dvd_left (show v ∣ n from ⟨a, hv.trans (mul_comm _ _)⟩)).of_dvd_right
      ⟨b, hu.trans (mul_comm _ _)⟩
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hcop)) hprod
  exact ⟨a, b, w, hab, hc, hv.trans (congrArg _ hw)⟩

/-- Complete factorization for every positive multiplier, with an
arbitrary positive exponent on the right. The valuation at two
is treated independently of the unitary divisor. -/
theorem quartic_diagonal_all {x y m z k : ℕ} (hxy : x.Coprime y) (hyx : y ≤ x)
    (hx : 0 < x) (hm : m ≠ 0) (hk : k ≠ 0) (he : x ^ 4 - y ^ 4 = m * z ^ k) :
    ∃ (a b t : ℕ) (α β : GI), m = a * b ∧ a.Coprime b ∧ (t = 1 ∨ t = 2) ∧
      (⟨x, y⟩ : GI) = α * β ^ k ∧ IsCoprime α.re α.im ∧
      α.norm = (t : ℤ) * a ∧ α.norm * β.norm ^ k = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
  obtain ⟨t, n, ht, htn, ho⟩ := odd_part hxy
  have hdn : n ∣ x ^ 2 + y ^ 2 := ⟨t, by rw [mul_comm, htn]⟩
  have hnx : n.Coprime (x ^ 2) := Nat.Coprime.of_dvd_left hdn
    (Nat.coprime_self_add_left.mpr ((hxy.symm.pow_left 2).pow_right 2))
  have hnd : n.Coprime (x ^ 2 - y ^ 2) := by
    have hsum : n.Coprime (2 * x ^ 2) := ho.mul_right hnx
    have hle : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hyx _
    rw [show 2 * x ^ 2 = (x ^ 2 - y ^ 2) + t * n by omega] at hsum
    exact (Nat.coprime_add_mul_right_right _ _ _).mp hsum
  have hnt : n.Coprime t := ht.elim (fun h => by simp [h]) (fun h => h.symm ▸ ho)
  have he' : n * (t * (x ^ 2 - y ^ 2)) = m * z ^ k := by
    rw [mul_left_comm, ← mul_assoc, htn, ← he, ← Nat.sq_sub_sq, ← pow_mul, ← pow_mul]
  obtain ⟨a,b,w,hab,hcop,hna⟩ := split_multiplier hm (hnt.mul_right hnd) he'
  have hdw : w ∣ n := hna.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ hk) a
  have hw : w.Coprime (2 * x) := Nat.Coprime.of_dvd_left hdw
    (ho.mul_right ((Nat.coprime_pow_right_iff (by decide : 0 < 2) n x).mp hnx))
  have hmw : x ^ 2 + y ^ 2 = t * a * w ^ k := by rw [← htn, hna, mul_assoc]
  have hn : (⟨x, y⟩ : GI).norm = ((t*a : ℕ) : ℤ) * (w : ℤ) ^ k := by
    rw [Zsqrtd.norm_def]
    have h : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = ((t*a : ℕ) : ℤ) * (w : ℤ) ^ k := by
      exact_mod_cast hmw
    rw [← h]
    ring
  have htr : (⟨x, y⟩ : GI) + star ⟨x, y⟩ = ↑(2 * x) := by
    ext <;> simp; ring
  have hw0 : w ≠ 0 := by
    intro h
    have hh : 0 < x ^ 2 + y ^ 2 := by positivity
    simp [h, hk] at hmw
    omega
  obtain ⟨α, β, hu, hα, hβ⟩ := gaussian_split hk hn htr hw hw0
  refine ⟨a,b,t,α,β,hab,hcop,ht,hu,Zsqrtd.isCoprime_of_dvd_isCoprime hxy.isCoprime ⟨_,hu⟩,
    by rw [hα, Nat.cast_mul], ?_⟩
  rw [hα, hβ]
  exact_mod_cast hmw.symm

#print axioms split_multiplier
#print axioms quartic_diagonal_all

#print axioms rotate
#print axioms Rotation.pow_four
#print axioms Rotation.norm
#print axioms Rotation.primitive
#print axioms Rotation.mul_right
#print axioms Rotation.coords
#print axioms root_bound
#print axioms quartic_search
#print axioms split_prime_power
#print axioms odd_part
#print axioms norm_shape
#print axioms gaussian_split
#print axioms general_diagonal
#print axioms quartic_diagonal
end PowerSumCert
