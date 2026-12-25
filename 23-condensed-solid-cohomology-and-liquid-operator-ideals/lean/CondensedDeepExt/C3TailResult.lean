import CondensedDeepExt.C3TailBound

noncomputable section
open Module Finset
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedDeep CondensedDeep.Grass
namespace CondensedDeepExt.C3Tail

open scoped Classical

lemma log_price {z : ℝ} (hz : 0 < z) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 0 < q → digits q ^ 3 ≤ B * (q:ℝ)^z := by
  let a := z/3
  have ha : 0 < a := by unfold a; positivity
  let y := (2:ℝ)^a
  have hy : 1 < y := Real.one_lt_rpow (by norm_num) ha
  have h : 0 < y-1 := sub_pos.mpr hy
  refine ⟨(y/(y-1))^3, by positivity, fun q hq => ?_⟩
  let n := Nat.log 2 q
  have he : digits q ≤ y/(y-1) * (q:ℝ)^a := by
    have hb := one_add_mul_le_pow (show -2 ≤ y-1 by linarith) (n+1)
    rw [show 1+(y-1) = y by ring, pow_succ', Nat.cast_add,Nat.cast_one] at hb
    have hle : y^n ≤ (q:ℝ)^a := by
      unfold y
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 hq.ne') ha.le
    change (n:ℝ)+1 ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ h]
    linarith only [hb,mul_le_mul_of_nonneg_left hle (zero_lt_one.trans hy).le]
  have hl := pow_le_pow_left₀ (zero_le_one.trans (digits_ge q)) he 3
  rwa [mul_pow, ← Real.rpow_mul_natCast (by positivity), show a*↑(3:ℕ) = z by unfold a; norm_num] at hl

lemma limit_bound {d e Q : ℕ} {K : ℝ} (hd : 0 < d)
    (h : ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      HalfCost (eye (ι := Fin d → ZMod q)) (K * (q:ℝ)^e * digits q ^ 3)) :
    Tensor.expn ≤ (e:ℝ)/d := by
  apply le_of_forall_gt
  intro x hx
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let z := (d*x-e)/2
  have hz : 0 < z := by unfold z; linarith only [(div_lt_iff₀ hd').mp hx]
  obtain ⟨B,hB,he⟩ := log_price hz
  obtain ⟨m,hm⟩ := exists_nat_gt ((|K| * B) ^ z⁻¹)
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (m+Q)
  let _ : Fact q.Prime := ⟨hp⟩
  have hv := h q (by omega)
  let a := K * (q:ℝ)^e * digits q ^ 3
  let D := Fin d → ZMod q
  have hn : Fintype.card D = q^d := by simp [D,ZMod.card]
  have hl : 2 ≤ Fintype.card D := by
    rw [hn]
    exact hp.two_le.trans (Nat.le_self_pow hd.ne' _)
  have hc : 1 < (Fintype.card D:ℝ) := by exact_mod_cast (show 1 < Fintype.card D by omega)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) ((pointwise_lower hl).trans (N_upper rfl hv))
  have hb : Real.logb (Fintype.card D) a ∈ Tensor.Orders :=
    ⟨D,inferInstance,inferInstance,a,hl,ha,hv,rfl⟩
  apply (csInf_le Tensor.bounded hb).trans_lt
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
  have ht : |K| * B < (q:ℝ)^z := by
    have hq' : (|K| * B) ^ z⁻¹ < (q:ℝ) := hm.trans_le (by exact_mod_cast (show m ≤ q by omega))
    rw [← Real.rpow_inv_rpow (show 0 ≤ |K| * B by positivity) hz.ne']
    exact Real.rpow_lt_rpow (by positivity) hq' hz
  rw [Real.logb_lt_iff_lt_rpow hc ha,hn,Nat.cast_pow,← Real.rpow_natCast_mul hq0.le]
  have hD := zero_lt_one.trans_le (digits_ge q)
  calc
    a ≤ |K| * (q:ℝ)^e * (B*(q:ℝ)^z) := by
      unfold a
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
        (he q hp.pos) (by positivity) (by positivity)
    _ = (|K| * B) * ((q:ℝ)^e * (q:ℝ)^z) := by ring
    _ < (q:ℝ)^z * ((q:ℝ)^e * (q:ℝ)^z) := mul_lt_mul_of_pos_right ht (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (q:ℝ) e, ← Real.rpow_add hq0, ← Real.rpow_add hq0,
        show z+(↑e+z) = ↑d*x by unfold z; ring]

variable {r w e : ℕ} {K : ℝ}

theorem fixed_polylog (hr : 1 ≤ r) (Q : ℕ) (he : r^2+w+w ≤ e)
    (lead : ∀ {q : ℕ} [Fact q.Prime], 11 ≤ q → 4*r ≤ q → 2*(2*r+1)^8 < q → Q ≤ q →
      ∀ (A : (Fin (r^2+w) → ZMod q) → Module.End (ZMod q) (Fin (2*r) → ZMod q)),
      HalfCost (fun i j => ((invariantSpaces r (A i-A j)).card:ℝ) /
        Fintype.card (Spaces q (Fin (2*r) → ZMod q) r)) (K * (q:ℝ)^e * digits q ^ 3)) :
    Tensor.expn ≤ (e:ℝ)/(↑(r^2+w):ℝ) := by
  obtain ⟨B,hB,h⟩ := Tensor.tensor (1/3) (Feedback.seed_strict.trans (by norm_num))
  let M := 2*(2*r+1)^8
  let R := reserve (r^2+w) M B
  apply limit_bound (Q := Q + 11 + 4*r + M+1) (K := 2*(K+R)) (by positivity)
  intro q _ hq
  have h₀ : 3 ≤ q := by omega
  have h₁ : 4*r ≤ q := by omega
  have h₂ : 2*(2*r+1)^8 < q := by change M < q; omega
  let G := Fin (r^2+w) → ZMod q
  let V := Fin (2*r) → ZMod q
  have hv : finrank (ZMod q) V = 2*r := by simp [V]
  have hn : Fintype.card G = q^(r^2+w) := by simp [G,ZMod.card]
  obtain ⟨A,_,hs⟩ := family q G V (by rw [hv]; omega) r
  rw [hv] at hs
  let C (i j : G) := (invariantSpaces r (A i-A j)).card
  let H := Fintype.card (Spaces q V r)
  have hh : q^(r^2) ≤ H := spaces_lower h₀ hv
  have hu : H ≤ 2*q^(r^2) := by
    have e' := subspace_count h₀ hv (show r ≤ 2*r by omega)
    rw [Nat.card_eq_fintype_card,show 2*r-r = r by omega,← pow_two] at e'
    exact e'
  have hz (i : G) : C i i = H := by unfold C; rw [sub_self,count_diag]
  have hc (i j : G) : C i j ≤ H := count_upper _ _
  have hm := lead (by omega) h₁ h₂ (by omega) (fun i => A i)
  have hs' (j : G) (b : ℕ) : ((univ.erase j).filter
      (fun i => b ≤ C i j)).card * b^3 ≤ M * Fintype.card G := by
    convert! hs j b using 1
    congr 2
    ext i
    simp [C]
  have ht := identity_cost hB h (M := M) (by unfold M; positivity)
    (by omega) hn hh hz hc hs' hu hm
  have hR : 0 ≤ R := by unfold R reserve; positivity
  have hd := zero_lt_one.trans_le (digits_ge q)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  refine ht.mono ?_
  rw [mul_assoc (2:ℝ) (K+R),mul_assoc (2:ℝ),add_mul,add_mul]
  gcongr

theorem fixed_exp (hr : 1 ≤ r) (Q : ℕ)
    (lead : ∀ {q : ℕ} [Fact q.Prime], 11 ≤ q → 4*r ≤ q → 2*(2*r+1)^8 < q → Q ≤ q →
      ∀ (A : (Fin (r^2+w) → ZMod q) → Module.End (ZMod q) (Fin (2*r) → ZMod q)),
      HalfCost (fun i j => ((invariantSpaces r (A i-A j)).card:ℝ) /
        Fintype.card (Spaces q (Fin (2*r) → ZMod q) r)) (K * (q:ℝ)^(r^2+w+w+1))) :
    Tensor.expn ≤ ((r^2+w+w+1:ℕ):ℝ)/((r^2+w:ℕ):ℝ) := by
  apply fixed_polylog (K := |K|) hr Q (by omega)
  intro q _ hq hs hm hu A
  refine (lead hq hs hm hu A).mono ?_
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (digits_ge q)))

theorem fixed_bound (hr : 1 ≤ r) (Q : ℕ)
    (lead : ∀ {q : ℕ} [Fact q.Prime], 11 ≤ q → 4*r ≤ q → 2*(2*r+1)^8 < q → Q ≤ q →
      ∀ (A : (Fin (r^2+w) → ZMod q) → Module.End (ZMod q) (Fin (2*r) → ZMod q)),
      HalfCost (fun i j => ((invariantSpaces r (A i-A j)).card:ℝ) /
        Fintype.card (Spaces q (Fin (2*r) → ZMod q) r)) (K * (q:ℝ)^(r^2+w+w+1))) :
    C3.exponent ≤ ((r^2+w+w+1:ℕ):ℝ)/((r^2+w:ℕ):ℝ) :=
  Tensor.lower.trans (fixed_exp hr Q lead)

end CondensedDeepExt.C3Tail
