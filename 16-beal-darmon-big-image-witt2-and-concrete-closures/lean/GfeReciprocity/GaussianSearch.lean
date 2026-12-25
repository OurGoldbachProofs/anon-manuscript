import GfeReciprocity.QuarticGaussian
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Prime.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerSumCert

theorem exclude_sum {x y p k : ℕ} (hp : p.Prime) (hxy : x.Coprime y) (hk : k ≠ 0)
    (hf : ∀ t : ZMod p, t ^ k ≠ -1) : ¬p ∣ x ^ k + y ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  have hpn : ¬p ∣ y := by
    intro hy
    have hx := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
      (hy.trans (dvd_pow_self _ hk))).mpr hd)
    exact hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hx hy)
  have hne : (y : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hpn
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  apply hf ((x : ZMod p) / (y : ZMod p))
  rw [div_pow, div_eq_iff (pow_ne_zero _ hne), neg_one_mul]
  exact eq_neg_of_add_eq_zero_left he

theorem exclude_fourth {x y p : ℕ} (hxy : x.Coprime y)
    (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    ¬p ∣ x ^ 4 + y ^ 4 := by
  apply exclude_sum _ hxy (by decide)
  · rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem inert {x y p : ℕ} (hxy : x.Coprime y)
    (hp : p = 3 ∨ p = 7 ∨ p = 11) (a : ℕ) : (p ^ a).Coprime (x ^ 2 + y ^ 2) := by
  have h : p.Prime := by rcases hp with rfl | rfl | rfl <;> decide +kernel
  apply Nat.Coprime.pow_left
  apply h.coprime_iff_not_dvd.mpr
  apply exclude_sum h hxy (by decide)
  rcases hp with rfl | rfl | rfl <;> decide +kernel

local notation "GI" => GaussianInt

theorem prime_of_norm {π : GI} {p : ℕ} (hp : p.Prime) (hn : π.norm = p) : Prime π := by
  have hn' : π.norm.natAbs = p := by simp [hn]
  apply irreducible_iff_prime.mp
  refine ⟨fun h => hp.ne_one (hn'.symm.trans (Zsqrtd.norm_eq_one_iff.mpr h)), ?_⟩
  intro a b he
  rw [he, Zsqrtd.norm_mul, Int.natAbs_mul] at hn'
  rw [← Zsqrtd.norm_eq_one_iff, ← Zsqrtd.norm_eq_one_iff]
  simpa only [Nat.isUnit_iff] using hp.prime.irreducible.isUnit_or_isUnit hn'.symm

theorem primitive_part {α π : GI} {p a : ℕ} {t : ℤ}
    (hα : IsCoprime α.re α.im) (hp : p.Prime) (hπ : π.norm = p)
    (hcop : IsCoprime π (star π))
    (he : α.norm = t * (p : ℤ) ^ a) :
    ∃ u : GI, u.norm = t ∧ (α = u * π ^ a ∨ α = u * (star π) ^ a) := by
  have hprime := prime_of_norm hp hπ
  have hpπ : (p : GI) = π * star π := by rw [← Zsqrtd.norm_eq_mul_conj, hπ]; simp
  have hd : π ^ a ∣ α * star α := by
    rw [← Zsqrtd.norm_eq_mul_conj, he, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hpπ, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hf {v : GI} (hv : v.norm = p) (h : v ^ a ∣ α) :
      ∃ u : GI, u.norm = t ∧ α = u * v ^ a := by
    obtain ⟨u, hu⟩ := h
    refine ⟨u, ?_, hu.trans (mul_comm _ _)⟩
    have hn : (v ^ a).norm = v.norm ^ a := map_pow Zsqrtd.normMonoidHom v a
    rw [hu, Zsqrtd.norm_mul, hn, hv, mul_comm] at he
    exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) he
  by_cases h : π ∣ α
  · have hnot : ¬π ∣ star α := by
      rintro ⟨w, hw⟩
      have hs : star π ∣ α := ⟨star w, by simpa [star_mul, mul_comm] using congrArg star hw⟩
      have hd' : ((p : ℤ) : GI) ∣ α := by
        rw [Int.cast_natCast, hpπ]
        exact hcop.mul_dvd h hs
      obtain ⟨hre, him⟩ := (Zsqrtd.intCast_dvd _ _).mp hd'
      exact hp.ne_one (Int.isUnit_iff_natAbs_eq.mp (hα.isUnit_of_dvd' hre him))
    obtain ⟨u, hu, heq⟩ := hf hπ (hprime.pow_dvd_of_dvd_mul_right a hnot hd)
    exact ⟨u, hu, Or.inl heq⟩
  · obtain ⟨v, hv⟩ := hprime.pow_dvd_of_dvd_mul_left a h hd
    have h' : (star π) ^ a ∣ α := ⟨star v, by
      simpa [star_mul, star_pow, mul_comm] using congrArg star hv⟩
    obtain ⟨u, hu, heq⟩ := hf ((Zsqrtd.norm_conj π).trans hπ) h'
    exact ⟨u, hu, Or.inr heq⟩


theorem split_examples :
    let u : GI := ⟨2, 1⟩
    let v : GI := ⟨3, 2⟩
    u.norm = 5 ∧ IsCoprime u (star u) ∧ v.norm = 13 ∧ IsCoprime v (star v) := by
  exact ⟨by decide, ⟨⟨1,-1⟩, -1, by decide⟩, by decide, ⟨⟨1,-2⟩, -2, by decide⟩⟩

theorem small_norm {u : GI} (h : u.norm = 1 ∨ u.norm = 2) :
    ∃ t : GI, (t = 1 ∨ t = ⟨1,1⟩) ∧ Rotation u t := by
  obtain ⟨v, hv, hx, hy⟩ := rotate (u := u) (GaussianInt.norm_pos.mp (by omega))
  have hn := hv.norm
  obtain ⟨x, y⟩ := v
  change 0 < x at hx
  change 0 ≤ y at hy
  have hxy : x * x + y * y ≤ 2 := by
    have h' : (⟨x,y⟩ : GI).norm ≤ 2 := by omega
    simpa [Zsqrtd.norm_def] using h'
  have hx' : x ≤ 1 := by
    by_contra! h
    nlinarith only [hxy, h, sq_nonneg y]
  have hy' : y ≤ 1 := by
    by_contra! h
    nlinarith only [hxy, h, sq_nonneg x]
  refine ⟨⟨x,y⟩, ?_, hv⟩
  interval_cases x; interval_cases y <;> decide

theorem Rotation.trans {a b c : GI} (hab : Rotation a b) (hbc : Rotation b c) :
    Rotation a c := by
  have h : (⟨0,1⟩ : GI) * ⟨0,1⟩ = -1 := by decide
  rcases hab with rfl | rfl | rfl | rfl <;>
    rcases hbc with rfl | rfl | rfl | rfl <;> simp [Rotation, ← mul_assoc, h]

theorem Rotation.mul {a b c d : GI} (hab : Rotation a b) (hcd : Rotation c d) :
    Rotation (a * c) (b * d) := by
  apply (hab.mul_right c).trans
  rw [mul_comm b, mul_comm b]
  exact hcd.mul_right b

theorem Rotation.pow {u v : GI} (h : Rotation u v) (k : ℕ) :
    Rotation (u ^ k) (v ^ k) := by
  induction k with
  | zero => simp [Rotation]
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Exactly the three possible split factors and the two factors at 2. -/
def Listed (π : GI) (a : ℕ) (f : GI) : Prop :=
  ∃ t s : GI, (t = 1 ∨ t = ⟨1,1⟩) ∧ (s = 1 ∨ s = π ^ a ∨ s = (star π) ^ a) ∧ f = t * s

theorem list_complete {α π : GI} {p a : ℕ} (hα : IsCoprime α.re α.im)
    (hp : p.Prime) (hπ : π.norm = p) (hcop : IsCoprime π (star π))
    (he : α.norm = 1 ∨ α.norm = 2 ∨ α.norm = (p : ℤ) ^ a ∨ α.norm = 2 * (p : ℤ) ^ a) :
    ∃ f : GI, Listed π a f ∧ Rotation α f := by
  by_cases h : α.norm = 1 ∨ α.norm = 2
  · obtain ⟨t, ht, hr⟩ := small_norm h
    exact ⟨t, ⟨t, 1, ht, Or.inl rfl, (mul_one _).symm⟩, hr⟩
  have he' : ∃ u : ℤ, (u = 1 ∨ u = 2) ∧ α.norm = u * (p : ℤ) ^ a := by
    rcases he with h₁ | h₂ | h₃ | h₄
    · exact False.elim (h (Or.inl h₁))
    · exact False.elim (h (Or.inr h₂))
    · exact ⟨1, Or.inl rfl, by simpa using h₃⟩
    · exact ⟨2, Or.inr rfl, h₄⟩
  obtain ⟨u, hu, heq⟩ := he'
  obtain ⟨v, hv, hfac⟩ := primitive_part hα hp hπ hcop heq
  obtain ⟨t, ht, hr⟩ := small_norm (u := v) (by rw [hv]; exact hu)
  rcases hfac with rfl | rfl
  · exact ⟨_, ⟨t, π ^ a, ht, Or.inr (Or.inl rfl), rfl⟩, hr.mul_right _⟩
  · exact ⟨_, ⟨t, (star π) ^ a, ht, Or.inr (Or.inr rfl), rfl⟩, hr.mul_right _⟩

/-- The tighter exact k-th root bound used in the extended search. -/
theorem gauss_search {x y p a z k r Q : ℕ} {π : GI} (hxy : x.Coprime y) (hyx : y ≤ x)
    (hx : 0 < x) (hp : p.Prime) (hπ : π.norm = p) (hcop : IsCoprime π (star π))
    (hr0 : r ≠ 0) (hr : r.Coprime (x ^ 2 + y ^ 2)) (hk : k ≠ 0)
    (he : x ^ 4 - y ^ 4 = r * (p ^ a * z ^ k)) (hQ : x ^ 4 ≤ Q) :
    ∃ f β : GI, Listed π a f ∧ 0 < β.re ∧ 0 ≤ β.im ∧
      β.norm.natAbs ^ k ≤ 2 * (Nat.sqrt Q + 1) / f.norm.natAbs ∧
      let c := f * β ^ k
      ((c.re.natAbs = x ∧ c.im.natAbs = y) ∨ (c.re.natAbs = y ∧ c.im.natAbs = x)) := by
  obtain ⟨α, β, h, hc, hm, hh⟩ := general_diagonal hxy hyx hx hp hr0 hr hk he
  have hne : (⟨x, y⟩ : GI) ≠ 0 := fun heq =>
    hx.ne' (by simpa using congrArg Zsqrtd.re heq)
  rw [h] at hne
  have hα : α ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hβ : β ≠ 0 := fun h0 => hne (by simp [h0, hk])
  obtain ⟨f, hf, hu⟩ := list_complete hc hp hπ hcop hm
  obtain ⟨v, hv, hv₁, hv₂⟩ := rotate hβ
  refine ⟨f, v, hf, hv₁, hv₂, ?_, ?_⟩
  · have hn : 0 < α.norm.natAbs := Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr hα).ne'
    rw [hu.norm, hv.norm, Nat.le_div_iff_mul_le hn, mul_comm]
    have heq : (α.norm.natAbs : ℤ) * (β.norm.natAbs : ℤ) ^ k =
        (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
      rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm, hh]
    have heq' : α.norm.natAbs * β.norm.natAbs ^ k = x ^ 2 + y ^ 2 := by exact_mod_cast heq
    have hx' : x ^ 2 ≤ Nat.sqrt Q := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hQ)
    have hy' := Nat.pow_le_pow_left hyx 2
    omega
  · have hr' := hu.mul (hv.pow k)
    rw [← h] at hr'
    simpa using hr'.coords


theorem fourth_mod_16 (x : ℕ) :
    ((x : ZMod 16) ^ 4 = 0 ∧ 2 ∣ x) ∨ (x : ZMod 16) ^ 4 = 1 := by
  have h : ∀ z : ZMod 16, (z ^ 4 = 0 ∧ 2 ∣ z.val) ∨ z ^ 4 = 1 := by decide +kernel
  rcases h x with ⟨hx, hy⟩ | hx
  · rw [ZMod.val_natCast] at hy
    exact Or.inl ⟨hx, by omega⟩
  · exact Or.inr hx

theorem fourth_mod_5 (x : ℕ) (h : ¬5 ∣ x) : (x : ZMod 5) ^ 4 = 1 := by
  have h' : ∀ z : ZMod 5, z ≠ 0 → z ^ 4 = 1 := by decide +kernel
  exact h' _ (mt (ZMod.natCast_eq_zero_iff _ _).mp h)

theorem separated_five {x y z i j : ℕ} {s t : ℤ}
    (hi : 0 < i) (hj : j = 1 ∨ j = 2 ∨ j = 3) (ht : t = 1 ∨ t = -1)
    (hy : ¬5 ∣ y) (hz : ¬5 ∣ z)
    (he : s * 5 ^ i * (x : ℤ) ^ 4 + t * 7 ^ j * (y : ℤ) ^ 4 + (z : ℤ) ^ 4 = 0) :
    t = 1 ∧ j = 2 := by
  have h := congrArg (fun n : ℤ => (n : ZMod 5)) he
  push_cast at h
  rw [fourth_mod_5 y hy, fourth_mod_5 z hz, show (5 : ZMod 5) = 0 by decide,
    zero_pow hi.ne', mul_zero, zero_mul, zero_add, mul_one] at h
  rcases ht with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact ⟨rfl,rfl⟩ | exact False.elim ((by decide +kernel : ¬_) h)

/-- Two nonabsorbable multipliers on two different terms cannot occur.
The leading sign was normalized so the pure fourth power has sign +. -/
theorem separated_exclusion {x y z i j : ℕ} {s t : ℤ}
    (hi : i = 1 ∨ i = 2 ∨ i = 3) (hj : j = 1 ∨ j = 2 ∨ j = 3)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hy : ¬5 ∣ y) (hz : ¬5 ∣ z) (hodd : ¬(2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z)) :
    s * 5 ^ i * (x : ℤ) ^ 4 + t * 7 ^ j * (y : ℤ) ^ 4 + (z : ℤ) ^ 4 ≠ 0 := by
  intro he
  obtain ⟨rfl, rfl⟩ := separated_five (by omega) hj ht hy hz he
  have h := congrArg (fun n : ℤ => (n : ZMod 16)) he
  push_cast at h
  rw [show (49 : ZMod 16) = 1 by decide, one_mul] at h
  rcases fourth_mod_16 x with ⟨hx, hx'⟩ | hx <;>
    rcases fourth_mod_16 y with ⟨hy, hy'⟩ | hy <;>
    rcases fourth_mod_16 z with ⟨hz, hz'⟩ | hz <;> rw [hx,hy,hz] at h
  · exact hodd ⟨hx',hy',hz'⟩
  all_goals
    rcases hs with rfl | rfl <;> rcases hi with rfl | rfl | rfl <;>
      exact (by decide +kernel : ¬_) h

#print axioms fourth_mod_16
#print axioms fourth_mod_5
#print axioms separated_five
#print axioms separated_exclusion
#print axioms split_examples
#print axioms small_norm
#print axioms Rotation.trans
#print axioms Rotation.mul
#print axioms Rotation.pow
#print axioms list_complete
#print axioms gauss_search
#print axioms exclude_sum
#print axioms exclude_fourth
#print axioms inert
#print axioms prime_of_norm
#print axioms primitive_part
end PowerSumCert
