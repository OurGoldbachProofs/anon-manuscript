import AffineShiftedStrip.PrimitiveFourier
import AffineShiftedStrip.PolynomialCRT

namespace AffineShiftedStrip.Sieve
open Polynomial Places Singular
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] {k m : ℕ}

theorem primitive_iff {g : K[X]} (χ : MulChar (AdjoinRoot g) ℂ) :
    Primitive χ ↔ ∀ d : K[X], d ∣ g → ¬g ∣ d →
      ∃ u : (AdjoinRoot g)ˣ, AdjoinRoot.mk g d ∣ (u:AdjoinRoot g)-1 ∧ χ u ≠ 1 := by
  constructor
  · exact fun h d _ hd => h _ (mt AdjoinRoot.mk_eq_zero.mp hd)
  intro h x hx
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  have hn : ¬g ∣ EuclideanDomain.gcd a g :=
    fun hd => hx (AdjoinRoot.mk_eq_zero.mpr (hd.trans (EuclideanDomain.gcd_dvd_left _ _)))
  obtain ⟨u,hu,ne⟩ := h _ (EuclideanDomain.gcd_dvd_right _ _) hn
  refine ⟨u,?_,ne⟩
  apply dvd_trans _ hu
  rw [EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero]
  exact dvd_mul_right _ _

abbrev Centre (K : Type*) [Field K] (k : ℕ) :=
  Σ g : Monics K k, (AdjoinRoot g.val)ˣ

def numerator (c : Centre K k) := AdjoinRoot.modByMonicHom c.1.2.1 (c.2 : AdjoinRoot c.1.val)

theorem reduced (c : Centre K k) : IsCoprime (numerator c) c.1.val :=
  unit_residue.mp (by rw [numerator, AdjoinRoot.mk_leftInverse c.1.2.1]; exact c.2.isUnit)

theorem cross_ne {c d : Centre K k} (hne : c ≠ d) :
    numerator c * d.1.val - numerator d * c.1.val ≠ 0 := by
  intro hz
  have hdiv : c.1.val ∣ d.1.val := by
    apply (reduced c).symm.dvd_of_dvd_mul_left
    rw [sub_eq_zero.mp hz]
    exact dvd_mul_left _ _
  have eq : d.1 = c.1 := Subtype.ext (eq_of_monic_of_dvd_of_natDegree_le
    c.1.2.1 d.1.2.1 hdiv (by rw [c.1.2.2,d.1.2.2]))
  rcases c with ⟨g,b⟩
  rcases d with ⟨h,a⟩
  change h = g at eq
  subst h
  have e := mul_right_cancel₀ g.2.1.ne_zero (sub_eq_zero.mp hz)
  apply hne
  exact congrArg (Sigma.mk g) (Units.ext ((AdjoinRoot.mk_leftInverse g.2.1).injective e))

def distance (q : ℝ) (c d : Centre K k) : ℝ :=
  let N := numerator c * d.1.val - numerator d * c.1.val
  if N = 0 then 0 else q^N.natDegree / q^(c.1.val*d.1.val).natDegree

theorem separation {q : ℝ} (hq : 1 < q) {c d : Centre K k} (hne : c ≠ d) :
    (q^(2*k))⁻¹ ≤ distance q c d := by
  rw [distance,ite_eq_right (cross_ne hne),natDegree_mul c.1.2.1.ne_zero d.1.2.1.ne_zero,
    c.1.2.2,d.1.2.2,← two_mul,← one_div]
  exact div_le_div_of_nonneg_right (one_le_pow₀ hq.le) (pow_nonneg (by linarith) _)

def top (g : Monics K k) : AdjoinRoot g.val →ₗ[K] K :=
  (lcoeff K (k-1)).comp (AdjoinRoot.modByMonicHom g.2.1)

def phase (η : AddChar K ℂ) (g : Monics K k) : AddChar (AdjoinRoot g.val) ℂ :=
  η.compAddMonoidHom (top g).toAddMonoidHom

theorem repr_lt (g : Monics K k) (a : AdjoinRoot g.val) :
    (AdjoinRoot.modByMonicHom g.2.1 a).degree < k := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.modByMonicHom_mk]
  exact (degree_modByMonic_lt _ g.2.1).trans_eq (by rw [degree_eq_natDegree g.2.1.ne_zero,g.2.2])

theorem phase_primitive {η : AddChar K ℂ} (hη : η 1 ≠ 1) (g : Monics K k) :
    (phase η g).IsPrimitive := by
  intro a ha he
  let p := AdjoinRoot.modByMonicHom g.2.1 a
  have hp : AdjoinRoot.mk g.val p = a := AdjoinRoot.mk_leftInverse g.2.1 a
  have hn : p ≠ 0 := fun e => ha (by rw [← hp,e,map_zero])
  have hd : p.natDegree < k := by
    have ht : p.degree < k := repr_lt g a
    rwa [degree_eq_natDegree hn,Nat.cast_lt] at ht
  let j := k-1-p.natDegree
  let b := C p.leadingCoeff⁻¹ * X^j
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have ej : k-1 = p.natDegree+j := by unfold j; omega
  have lt : (p*b).degree < g.val.degree := by
    apply degree_lt_degree
    rw [g.2.2, natDegree_mul hn (by unfold b; simp [hc]), natDegree_C_mul (inv_ne_zero hc),
      natDegree_X_pow]
    omega
  have htop : top g (a * AdjoinRoot.mk g.val b) = 1 := by
    rw [← hp,← map_mul]
    change ((AdjoinRoot.modByMonicHom g.2.1) _).coeff (k-1) = 1
    rw [AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff g.2.1).mpr lt,
      show p*b = C p.leadingCoeff⁻¹ * (p*X^j) by unfold b; ring, coeff_C_mul, ej, coeff_mul_X_pow]
    exact inv_mul_cancel₀ hc
  apply hη
  rw [← htop]
  exact DFunLike.congr_fun he (AdjoinRoot.mk g.val b)

/-- The j-th digit at infinity is the coefficient of X⁻¹ after multiplication by X^j. -/
def digits (m : ℕ) (c : Centre K k) : Fin m → K :=
  fun j => top c.1 (AdjoinRoot.mk c.1.val (X^j.val) * c.2)

def frequency (η : AddChar K ℂ) (m : ℕ) (c : Centre K k) : AddChar (degreeLT K m) ℂ where
  toFun p := phase η c.1 (AdjoinRoot.mk c.1.val p.val * c.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by simp [add_mul,AddChar.map_add_eq_mul]

theorem frequency_eq {η : AddChar K ℂ} {c d : Centre K k}
    (h : frequency η m c = frequency η m d) {p : K[X]} (hp : p.degree < m) :
    phase η c.1 (AdjoinRoot.mk c.1.val p * c.2) =
      phase η d.1 (AdjoinRoot.mk d.1.val p * d.2) :=
  DFunLike.congr_fun h (⟨p,mem_degreeLT.mpr hp⟩ : degreeLT K m)

theorem frequency_dvd {η : AddChar K ℂ} (hη : η 1 ≠ 1) (hm : 2*k ≤ m)
    {c d : Centre K k} (h : frequency η m c = frequency η m d) : d.1.val ∣ c.1.val := by
  have hz : AdjoinRoot.mk d.1.val c.1.val * d.2 = 0 := by
    by_contra ne
    apply phase_primitive hη d.1 ne
    apply AddChar.ext
    intro a
    let p := AdjoinRoot.modByMonicHom d.1.2.1 a
    have hp : (c.1.val*p).degree < m := by
      rw [degree_mul,degree_eq_natDegree c.1.2.1.ne_zero,c.1.2.2]
      have hl : p.degree < k := repr_lt d.1 a
      have hb : (k : WithBot ℕ) + k ≤ m := by rw [← Nat.cast_add,Nat.cast_le]; omega
      exact lt_of_lt_of_le (WithBot.add_lt_add_left (WithBot.natCast_ne_bot _) hl) hb
    have ht := frequency_eq h hp
    rw [map_mul (AdjoinRoot.mk c.1.val),AdjoinRoot.mk_self,zero_mul,zero_mul,AddChar.map_zero_eq_one,map_mul (AdjoinRoot.mk d.1.val),
      show AdjoinRoot.mk d.1.val p = a from AdjoinRoot.mk_leftInverse d.1.2.1 a] at ht
    rw [AddChar.mulShift_apply,mul_right_comm]
    exact ht.symm
  exact AdjoinRoot.mk_eq_zero.mp (d.2.isUnit.mul_left_inj.mp (by rw [hz,zero_mul]))

theorem frequency_injective {η : AddChar K ℂ} (hη : η 1 ≠ 1) (hm : 2*k ≤ m) :
    Function.Injective (frequency (k := k) η m) := by
  rintro ⟨g,u⟩ ⟨f,v⟩ h
  have he : g = f := Subtype.ext (eq_of_monic_of_dvd_of_natDegree_le
    f.2.1 g.2.1 (frequency_dvd hη hm h) (by rw [f.2.2,g.2.2]))
  subst f
  apply congrArg (Sigma.mk g)
  apply Units.ext
  apply AddChar.to_mulShift_inj_of_isPrimitive (phase_primitive hη g)
  apply AddChar.ext
  intro a
  have ht := frequency_eq h (lt_of_lt_of_le (repr_lt g a)
    (show (k : WithBot ℕ) ≤ m from Nat.cast_le.mpr (by omega)))
  change phase η g (AdjoinRoot.mk g.val _ * u) = phase η g (AdjoinRoot.mk g.val _ * v) at ht
  rw [AdjoinRoot.mk_leftInverse g.2.1] at ht
  rw [AddChar.mulShift_apply,AddChar.mulShift_apply,mul_comm,mul_comm (v:AdjoinRoot g.val)]
  exact ht

theorem digits_injective [Fintype K] (hm : 2*k ≤ m) :
    Function.Injective (digits (K := K) (k := k) m) := by
  obtain ⟨η,hη⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)
  intro c d h
  apply frequency_injective hη hm
  apply AddChar.ext
  intro p
  change η (top c.1 (AdjoinRoot.mk c.1.val p.val * c.2)) =
    η (top d.1 (AdjoinRoot.mk d.1.val p.val * d.2))
  congr 1
  by_cases hz : p.val = 0
  · simp [hz]
  have hp : p.val.natDegree < m := by
    have hd := mem_degreeLT.mp p.2
    rwa [degree_eq_natDegree hz,Nat.cast_lt] at hd
  rw [p.val.as_sum_range_C_mul_X_pow' hp]
  simp only [map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e := congrFun h ⟨i,Finset.mem_range.mp hi⟩
  change top c.1 (AdjoinRoot.mk c.1.val (X^i) * c.2) =
    top d.1 (AdjoinRoot.mk d.1.val (X^i) * d.2) at e
  simp only [map_mul (AdjoinRoot.mk c.1.val),map_mul (AdjoinRoot.mk d.1.val),
    AdjoinRoot.mk_C, smul_mul_assoc, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul,e]

end
end AffineShiftedStrip.Sieve
