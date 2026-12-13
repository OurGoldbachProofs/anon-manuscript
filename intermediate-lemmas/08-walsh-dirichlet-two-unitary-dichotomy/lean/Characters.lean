import Midpoint

noncomputable section
namespace WD
open scoped ComplexConjugate
set_option autoImplicit false

abbrev I (p : ℕ) := Fin (N p)
abbrev J (p e : ℕ) := I e × I p
variable {p e q n : ℕ}

def idx (j : J p e) := j.2.val + N p * j.1.val
lemma bound (j : J p e) : idx j < N (p+e) := by
  rw [show N (p+e) = N e * N p by unfold N; rw [add_comm, pow_add]]
  exact (finProdFinEquiv j).isLt

lemma unique {i j : J p e} (h : idx i = idx j) : i = j :=
  finProdFinEquiv.injective (Fin.ext h)

def w (r x : I p) : ℂ :=
  ∏ t : Fin p, (-1 : ℂ)^((finFunctionFinEquiv.symm r t).val *
    (finFunctionFinEquiv.symm x t).val)

lemma ws (r x : I p) : w r x = w x r := by
  unfold w
  simp_rw [Nat.mul_comm (finFunctionFinEquiv.symm r _).val]

@[simp] lemma wc (r x : I p) : conj (w r x) = w r x := by simp [w]

@[simp] lemma ww (r x : I p) : w r x * w r x = 1 := by
  unfold w
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun t _ => by rw [← mul_pow]; simp

lemma wort (x y : I p) : ∑ r, w r x * w r y = if x = y then (N p : ℂ) else 0 := by
  let f (t : Fin p) (b : Fin 2) := (-1 : ℂ)^(b.val*(finFunctionFinEquiv.symm x t).val) *
    (-1 : ℂ)^(b.val*(finFunctionFinEquiv.symm y t).val)
  have aux (i j : Fin 2) : ∑ b : Fin 2, (-1 : ℂ)^(b.val*i.val) *
      (-1 : ℂ)^(b.val*j.val) = if i = j then 2 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  rw [← Equiv.sum_comp (finFunctionFinEquiv (n := p) (m := 2))]
  simp only [w, Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum f]
  by_cases h : x = y
  · subst y
    simp only [f, aux]; simp [N]
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (finFunctionFinEquiv.symm.injective.ne h)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by unfold f; rw [aux, ite_eq_right ht])

def z (p q : ℕ) : ℂ := (Complex.exp (2 * Real.pi * Complex.I / (N (q+(p+1)) : ℂ)))⁻¹
lemma root (p q : ℕ) : IsPrimitiveRoot (z p q) (N (q+(p+1))) :=
  (Complex.isPrimitiveRoot_exp _ (by unfold N; positivity)).inv

lemma phaseEq {v : ℂ} (hv : IsPrimitiveRoot v n) (hn : 0 < n) (x y : ℕ) :
    v^x = v^y ↔ x ≡ y [MOD n] := by
  have h (i : ℕ) : v^(i%n) = v^i := by rw [hv.eq_orderOf, pow_mod_orderOf]
  exact ⟨fun he => hv.pow_inj (Nat.mod_lt x hn) (Nat.mod_lt y hn)
    ((h x).trans (he.trans (h y).symm)), fun he => (h x).symm.trans
      ((congrArg (v^·) (show x%n = y%n from he)).trans (h y))⟩

lemma normPhase {v : ℂ} (hv : IsPrimitiveRoot v n) (hn : 0 < n) (x : ℕ) :
    conj (v^x) * v^x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
    hv.norm'_eq_one hn.ne']
  simp

lemma tones {v : ℂ} (hv : IsPrimitiveRoot v n) (hn : 0 < n) (x y : ℕ) :
    ∑ t : Fin n, conj ((v^x)^t.val) * (v^y)^t.val =
      if x % n = y % n then (n : ℂ) else 0 := by
  by_cases h : x % n = y % n
  · rw [ite_eq_left h, (phaseEq hv hn x y).mpr h]
    simp_rw [← pow_mul, normPhase hv hn]
    simp
  rw [ite_eq_right h]
  let a := conj (v^x) * v^y
  have ha : a ≠ 1 := by
    intro he
    have hne := hv.ne_zero hn.ne'
    exact h ((phaseEq hv hn x y).mp (mul_left_cancel₀ (by simp [hne] : conj (v^x) ≠ 0)
      ((normPhase hv hn x).trans he.symm)))
  simp_rw [map_pow (conj : ℂ →+* ℂ) (v^x), ← mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => a^i)]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr ha)
  rw [geom_sum_mul]
  unfold a
  rw [mul_pow, ← map_pow, ← pow_mul, mul_comm x, pow_mul, ← pow_mul v y n, mul_comm y n,
    pow_mul v n y, hv.pow_eq_one]
  simp

def base (p q i m : ℕ) := z p q ^ ((2*m+1)*u p q i)
def high (p q i h : ℕ) := ((z p q ^ N (p+1)) ^ u p q i)^h
def wave (p q i m y : ℕ) := ((z p q ^ N q)^((2*m+1)*c p q i))^y
def psi (p q x m : ℕ) := z p q ^ ((2*m+1)*u p q x)

theorem separate (p q i y m h : ℕ) (hp : p ≤ q+1) :
    psi p q (i+N q*y) (m+N p*h) =
    base p q i m * high p q i h * wave p q i m y := by
  unfold psi base high wave
  simp only [← pow_mul, ← pow_add]
  apply (phaseEq (root p q) (by unfold N; positivity) _ _).mpr
  refine ((midpoint p q i y hp).mul_left _).trans ?_
  convert (Nat.ModEq.modulus_mul_add (m := N (q+(p+1))) (a := h*c p q i*y)
    (b := (2*m+1)*u p q i + N (p+1)*u p q i*h + N q*((2*m+1)*c p q i)*y))
    using 1; unfold N; simp only [pow_add, pow_one]; ring

lemma highOrt (i j : J p e) :
    ∑ h : I (p+e), conj (high p (p+e) (idx i) h) * high p (p+e) (idx j) h =
    if i = j then (N (p+e) : ℂ) else 0 := by
  unfold high
  have hr := (root p (p+e)).pow (by unfold N; positivity)
    (show N (p+e+(p+1)) = N (p+1)*N (p+e) by unfold N; rw [add_comm, pow_add])
  rw [tones hr (by unfold N; positivity)]
  congr 1
  exact propext ⟨fun h => unique ((injectU _ _ _ _ h).eq_of_lt_of_lt (bound i) (bound j)),
    by rintro rfl; rfl⟩

lemma waveOrt (p q i m l : ℕ) :
    ∑ y : I p, conj (wave p q i m y) * wave p q i l y =
    if m % N p = l % N p then (N p : ℂ) else 0 := by
  let v := z p q ^ N q
  have hv : IsPrimitiveRoot v (N (p+1)) :=
    (root p q).pow (by unfold N; positivity) (pow_add _ _ _)
  have hr := hv.pow (by unfold N; positivity) (show N (p+1) = 2*N p by
    unfold N; rw [pow_succ, mul_comm])
  have hw (s y : ℕ) : wave p q i s y =
      (v^c p q i)^y * ((v^2)^(c p q i*s))^y := by
    change (v^_)^y = _
    rw [← mul_pow, ← pow_mul v 2, ← pow_add]
    ring_nf
  simp_rw [hw, map_mul, mul_mul_mul_comm (conj ((v^c p q i)^_)) _ ((v^c p q i)^_),
    ← pow_mul v (c p q i), normPhase hv (by unfold N; positivity), one_mul]
  rw [tones hr (by unfold N; positivity)]
  congr 1
  exact propext ⟨fun h => Nat.ModEq.cancel_left_of_coprime (cop p _ (oddC p q i)) h,
    fun h => Nat.ModEq.mul_left _ h⟩

end WD
