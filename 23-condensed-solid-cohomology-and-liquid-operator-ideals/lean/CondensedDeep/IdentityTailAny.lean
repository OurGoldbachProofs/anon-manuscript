import CondensedDeep.IdentityBlocks
import CondensedDeep.IdentityLimit

noncomputable section
namespace CondensedDeep.Varying
open CondensedDeep.Grass Finset CondensedAnalytic.OperatorIdeals.C3

def multiplier (r : ℕ) := 2*(2*r+1)^8
def dim (w r : ℕ) := r^2+w
def spill (w r : ℕ) : ℝ := (multiplier r : ℝ)^2 * Blocks.price (dim w r)

lemma spill_nn (w r : ℕ) : 0 ≤ spill w r :=
  mul_nonneg (sq_nonneg _) (Blocks.price_nn _)

lemma tail_exponent {q w r t : ℕ} (hq : 11 ≤ q) (ht : 3*t ≤ dim w r) :
    (q:ℝ)^(2*((dim w r-3*t:ℕ):ℝ)+(29:ℝ)/18*((3*t:ℕ):ℝ)+31) *
      ((q:ℝ)^(t+1)/(q:ℝ)^(r^2)) ≤ (q:ℝ)^(dim w r + w + 32) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [← Real.rpow_natCast (q:ℝ) (t+1),← Real.rpow_natCast (q:ℝ) (r^2),
    ← Real.rpow_natCast (q:ℝ) (dim w r+w+32), ← Real.rpow_sub hp,
    ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ q by omega))
  rw [Nat.cast_sub ht]
  unfold dim
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) t]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w r q H : ℕ} {C : ι → ι → ℕ}

theorem tail_cost (hq : 11 ≤ q) (hbig : 2*(2*r+1)^8 < q)
    (hn : Fintype.card ι = q^(dim w r)) (hH : q^(r^2) ≤ H)
    (hs : ∀ j b, ((univ.erase j).filter (fun i => b ≤ C i j)).card * b^3 ≤
      2*(2*r+1)^8*Fintype.card ι) (t : ℕ) (_ht : t ≤ r^2) :
    HalfCost (fun i j => if i ≠ j ∧ C i j ≠ 0 ∧ Nat.log q (C i j) = t then
      (C i j:ℝ)/H else 0) (spill w r * (q:ℝ)^(dim w r + w + 32)) := by
  let S (j : ι) := (univ.erase j).filter (fun i => q^t ≤ C i j)
  let E (i j : ι) := if i ≠ j ∧ C i j ≠ 0 ∧ Nat.log q (C i j) = t then
      (C i j:ℝ)/H else 0
  have hp : 0 < q := by omega
  have hm : 0 < multiplier r := by unfold multiplier; positivity
  have hcard (j : ι) : (S j).card * q^(3*t) ≤ multiplier r * q^(dim w r) := by
    have he := hs j (q^t)
    rw [hn,← pow_mul,mul_comm t] at he
    exact he
  have hz (i j : ι) (h : i ∉ S j) : E i j = 0 := by
    unfold E
    split
    · rename_i hh
      exfalso
      apply h
      apply mem_filter.mpr
      refine ⟨mem_erase.mpr ⟨hh.1,mem_univ _⟩, ?_⟩
      rw [← hh.2.2]
      exact Nat.pow_log_le_self _ hh.2.1
    · rfl
  change HalfCost E _
  by_cases ht : 3*t ≤ dim w r
  · let e := dim w r - 3*t
    let b := multiplier r * q^e
    have hex : e + 3*t = dim w r := Nat.sub_add_cancel ht
    have hb : 0 < b := Nat.mul_pos hm (pow_pos hp _)
    have hS (j : ι) : (S j).card ≤ 64*b := by
      have he : (S j).card ≤ b := by
        apply Nat.le_of_mul_le_mul_right _ (pow_pos hp (3*t))
        unfold b
        rw [mul_assoc, ← pow_add, hex]
        exact hcard j
      omega
    let u := (q:ℝ)^(t+1)/(q:ℝ)^(r^2)
    have hu : 0 ≤ u := by unfold u; positivity
    have hE (i j : ι) : |E i j| ≤ u := by
      unfold E
      split
      · rename_i hh
        rw [abs_of_nonneg (by positivity : 0 ≤ (C i j:ℝ)/H)]
        have h₁ : C i j ≤ q^(t+1) := by
          rw [← hh.2.2]
          exact (Nat.lt_pow_succ_log_self (by omega : 1 < q) _).le
        unfold u
        exact div_le_div₀ (by positivity) (by exact_mod_cast h₁)
          (by positivity) (by exact_mod_cast hH)
      · rw [abs_zero]; exact hu
    obtain ⟨D,ft,de,a,hD,ha,hid,fee⟩ := Blocks.cost hq ht hu e
    have hn' : Fintype.card ι ≤ b * Fintype.card D := by
      rw [hn]
      calc
        _ = q^e * q^(3*t) := by rw [← pow_add,hex]
        _ ≤ b * Fintype.card D := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hm) hD
    refine (Sparse.sparse_cost hb (Blocks.width_bound hn.le) S hS
      ((pow_pos hp _).trans_le hD) hn' E hu hE hz ha hid).mono ?_
    calc
      _ = (multiplier r:ℝ)^2 * ((2*((q^e:ℕ):ℝ))^2 *
          (((Blocks.width q (dim w r):ℝ)+1)*u)*a) := by unfold b; rw [Nat.cast_mul]; ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left fee (sq_nonneg _)).trans ?_
        rw [mul_assoc (Blocks.price _),spill,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (tail_exponent hq ht) (Blocks.price_nn _)) (sq_nonneg _)
  · have he (i j : ι) : E i j = 0 := by
      apply hz
      intro hij
      have hl := (card_pos.mpr ⟨i,hij⟩ : 0 < (S j).card)
      have he := (Nat.le_mul_of_pos_left _ hl).trans (hcard j)
      have hl' : multiplier r * q^(dim w r) < q^(dim w r + 1) := by
        rw [pow_succ,mul_comm (multiplier r)]
        exact Nat.mul_lt_mul_of_pos_left hbig (pow_pos hp _)
      exact (not_lt_of_ge (Nat.pow_le_pow_right hp (show dim w r+1 ≤ 3*t by omega)))
        (he.trans_lt hl')
    refine ⟨Fin 0,inferInstance,0,0,?_,?_⟩
    · intro i j; simp [he]
    · simpa using (mul_nonneg (spill_nn w r) (pow_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)
        (dim w r + w + 32)))

end CondensedDeep.Varying
