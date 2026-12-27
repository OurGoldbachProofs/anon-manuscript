import FranklUnionClosedEntropy.FucResampling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

def oneBit (b : Bool) : Word 1 := fun _ => b

def oneBitEquiv : Bool ≃ Word 1 where
  toFun := oneBit
  invFun := fun w => w 0
  left_inv := fun _ => rfl
  right_inv := fun w => by funext i; exact congrArg w (Subsingleton.elim 0 i)

theorem one_sum (g : Word 1 → ℝ) :
    ∑ w, g w = g (oneBit true) + g (oneBit false) := by
  rw [← Equiv.sum_comp oneBitEquiv, Fintype.sum_bool]
  rfl

noncomputable def coin (x : ℝ) (hx : 0 < x) (hx' : x < 1) : FinDist (Word 1) where
  p w := if w 0 then 1 - x else x
  nonneg w := by split_ifs <;> linarith
  sum_eq_one := by rw [one_sum]; simp [oneBit]

theorem one_entropy (μ : FinDist (Word 1)) :
    μ.ent = binEnt (μ.p (oneBit false)) := by
  have h := μ.sum_eq_one
  rw [one_sum] at h
  rw [FinDist.ent, one_sum, binEnt, add_comm,
    show 1 - μ.p (oneBit false) = μ.p (oneBit true) by linarith]

theorem one_or (a b : Bool) : bitOr (oneBit a) (oneBit b) = oneBit (a || b) := rfl

theorem one_inj (a b : Bool) : oneBit a = oneBit b ↔ a = b :=
  oneBitEquiv.injective.eq_iff

theorem coin_union {x : ℝ} (hx : 0 < x) (hx' : x < 1) (b : Bool) :
    (unionDist (coin x hx hx')).p (oneBit b) = if b then 1 - x^2 else x^2 := by
  rw [unionDist_p]
  simp only [one_sum, one_or, one_inj]
  cases b <;> simp [coin, oneBit] <;> ring

theorem coin_cross {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ((resampDist (coin x hx hx')).map (crossUnion 0)).p (oneBit false) =
      2 * x ^ 2 / (1 + x) := by
  have h : 0 < 1 - x ^ 2 := by nlinarith
  have h2 : 0 < x ^ 2 := by positivity
  have hc : ∀ ω : Quad 1, crossUnion 0 ω = bitOr ω.1 ω.2.2.1 := fun _ => rfl
  simp only [FinDist.map, Fintype.sum_prod_type, one_sum, hc, one_or, one_inj]
  simp only [Bool.or_true, Bool.true_or, Bool.false_or, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
  simp only [resampDist, one_or, one_inj, coin_union, Bool.false_or, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, h, h2, and_self, and_true, add_zero, zero_add]
  simp only [coin, oneBit, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

theorem posterior_scalar_ceiling :
    binEnt (740573708288 / 1608512000000) + 2 * binEnt (370286854144 / 1000000000000) <
      3 * binEnt (608512 / 1000000) := by
  have upper (v n a : ℕ) (hn : 0 < n) (hv : v ≤ n)
      (h : hbHi v n ≤ (a : ℤ) * n) : binEnt (v / (n : ℝ)) ≤ a / (UNIT : ℝ) := by
    refine le_trans (binEnt_le_hbHi hn hv) ?_
    have hc : (hbHi v n : ℝ) ≤ (a : ℝ) * n := by exact_mod_cast h
    push_cast
    rw [div_le_div_iff₀ (by unfold UNIT; positivity) (by unfold UNIT; positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) UNIT)]
  have lo := hbLo_le_binEnt (x := 608512) (n := 1000000) (by decide) (by decide)
  have h : (669408982 : ℤ) * 1000000 ≤ hbLo 608512 1000000 := by decide
  have h' : (669408982 : ℝ) * 1000000 ≤ (hbLo 608512 1000000 : ℝ) := by exact_mod_cast h
  have h₁ := upper 740573708288 1608512000000 690009056 (by decide) (by decide) (by decide)
  have h₂ := upper 370286854144 1000000000000 659108186 (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, UNIT] at lo h₁ h₂
  linarith only [lo,h',h₁,h₂]

theorem fixed_weights_wall :
    ∃ μ : FinDist (Word 1),
      (∀ i : Fin 1, (608512 : ℝ) / 1000000 ≤ (μ.map (fun w => w i)).p false) ∧
      (resampDist μ).H (crossUnion 0) + 2 * (unionDist μ).ent < 3 * μ.ent := by
  let q : ℝ := 608512 / 1000000
  have h : 0 < q := by unfold q; norm_num
  have h' : q < 1 := by unfold q; norm_num
  refine ⟨coin q h h', ?_, ?_⟩
  · intro i
    simp [FinDist.map,one_sum,coin,oneBit,q]
  · rw [FinDist.H,one_entropy,one_entropy,one_entropy,coin_cross,coin_union]
    change binEnt (2 * q^2 / (1 + q)) + 2 * binEnt (q^2) < 3 * binEnt q
    rw [show 2 * q^2 / (1 + q) = 740573708288 / 1608512000000 by unfold q; norm_num,
        show q^2 = 370286854144 / 1000000000000 by unfold q; norm_num]
    exact posterior_scalar_ceiling

end FranklUnionClosedEntropy
