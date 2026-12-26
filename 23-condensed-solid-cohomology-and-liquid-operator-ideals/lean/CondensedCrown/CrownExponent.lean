import CondensedCrown.CrownMatrix
import CondensedCrown.JointTable

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

open Budget CondensedDeepExt.C3Tail

lemma large_enough (P : ℕ → Prop) (A B C D : ℝ) (t : ℕ)
    (hp : ∀ q : ℕ, 5 ≤ q → t ≤ q → A ≤ q → B ≤ q → C ≤ q → D ≤ q → P q) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → P q := by
  obtain ⟨p,ha⟩ := exists_nat_gt A
  obtain ⟨u,hb⟩ := exists_nat_gt B
  obtain ⟨v,hc⟩ := exists_nat_gt C
  obtain ⟨w,hd⟩ := exists_nat_gt D
  refine ⟨max 5 (max t (max p (max u (max v w)))),fun q h => ?_⟩
  simp only [max_le_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact hp q h₁ h₂ (ha.le.trans (Nat.cast_le.mpr h₃)) (hb.le.trans (Nat.cast_le.mpr h₄))
    (hc.le.trans (Nat.cast_le.mpr h₅)) (hd.le.trans (Nat.cast_le.mpr h₆))

theorem threshold : ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → Large q ∧ Joint.tensorConstant ≤ q :=
  large_enough _ ((3:ℝ)^(n+1)+1) (4*((b:ℝ)^2+3)) ((((n*(b-d)+n+1:ℕ):ℝ)+2))
    Joint.tensorConstant (n+1) (fun _ H J K L M N => ⟨⟨H,J,K,L,M⟩,N⟩)

theorem finite_field {q : ℕ} [Fact q.Prime] (h : Large q) (ht : Joint.tensorConstant ≤ q) :
    HalfCost (eye (ι := Fin (n*b) → ZMod q))
      (Descent.factor (n+1) * (q:ℝ)^(n*b+allocation)) := by
  let U := Fin n → ZMod q
  let X := Fin d → ZMod q
  let Y := Fin (b-d) → ZMod q
  let G := Fin (n*b) → ZMod q
  have hn : finrank (ZMod q) U = n := by simp [U]
  have hx : finrank (ZMod q) X = d := by simp [X]
  have hy : finrank (ZMod q) Y = b-d := by simp [Y]
  let _ := hom_finite (q := q) U (X × Y)
  let _ := Fintype.ofFinite (U →ₗ[ZMod q] (X × Y))
  have hc : Fintype.card G = q^(n*b) := by simp [G,ZMod.card]
  have he : Fintype.card G = Fintype.card (U →ₗ[ZMod q] (X × Y)) := by
    rw [hc,Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,Module.finrank_linearMap,
      hn,Module.finrank_prod,hx,hy,Nat.add_sub_of_le params.2.1]
  let e := Fintype.equivOfCardEq he
  have hs := Joint.table (a := a) h.primeSize hy params.2.2.2
    (pow_pos (show 0 < q by have := h.field; omega) s)
  have hh := expand h hx hy hn ht hs e e.injective
  rw [hc,Nat.cast_pow,← pow_add] at hh
  exact hh

theorem finite_bound : Tensor.expn ≤ 28874/18375 := by
  obtain ⟨Q,hQ⟩ := threshold
  have he : (28874:ℝ)/18375 = (((n*b+allocation:ℕ):ℝ)/((n*b:ℕ):ℝ)) := by
    norm_num [n,b,allocation]
  rw [he]
  apply limit_bound (Q := Q) (K := Descent.factor (n+1)) (by norm_num [n,b])
  intro q _ hq
  obtain ⟨h,ht⟩ := hQ q hq
  have hf := Descent.factor_nn (n+1)
  exact (finite_field h ht).mono (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (digits_ge q)))

theorem identity_exponent :
    C3.exponent ≤ 28874/18375 ∧ (28874:ℝ)/18375 = 11/7 - 1/18375 ∧
    (28874:ℝ)/18375 < 11/7 :=
  ⟨Tensor.lower.trans finite_bound,by norm_num⟩

end CondensedCrown.Crown
