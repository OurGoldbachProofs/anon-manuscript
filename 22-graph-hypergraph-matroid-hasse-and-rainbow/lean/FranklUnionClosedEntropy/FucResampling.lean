/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucChainRule

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

abbrev Word (n : ℕ) := Fin n → Bool

def bitOr {n : ℕ} (x y : Word n) : Word n := fun i => x i || y i

lemma bitOr_comm {n : ℕ} (x y : Word n) : bitOr x y = bitOr y x := by
  funext i; simp [bitOr, Bool.or_comm]

abbrev Quad (n : ℕ) := Word n × Word n × Word n × Word n

def pairState (a b : Bool) : Fin 4 :=
  match a, b with
  | false, false => 0
  | false, true  => 1
  | true,  false => 2
  | true,  true  => 3

def statePair (s : Fin 4) : Bool × Bool :=
  match s with
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, false)
  | ⟨3, _⟩ => (true, true)

def pairStateEquiv : Bool × Bool ≃ Fin 4 where
  toFun p := pairState p.1 p.2
  invFun := statePair
  left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  right_inv := fun s => by fin_cases s <;> rfl

lemma statePair_pairState (a b : Bool) : statePair (pairState a b) = (a, b) :=
  pairStateEquiv.left_inv (a, b)

lemma pairState_or_eq_false (a b : Bool) : (a || b) = false ↔ pairState a b = 0 := by
  cases a <;> cases b <;> decide

def isCompat (d f : Fin 4) : Bool := (d == 0) == (f == 0)

lemma isCompat_pairState (a₁ b₁ a₂ b₂ : Bool) :
    isCompat (pairState a₁ b₁) (pairState a₂ b₂) = true ↔ (a₁ || b₁) = (a₂ || b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide

def crossBit (k : Fin 4) (d f : Fin 4) : Bool :=
  let p := statePair d
  let q := statePair f
  match k with
  | ⟨0, _⟩ => p.1 || q.1
  | ⟨1, _⟩ => p.1 || q.2
  | ⟨2, _⟩ => p.2 || q.1
  | ⟨3, _⟩ => p.2 || q.2

lemma crossBit_pairState (k : Fin 4) (a₁ b₁ a₂ b₂ : Bool) :
    crossBit k (pairState a₁ b₁) (pairState a₂ b₂) =
      match k with
      | ⟨0, _⟩ => a₁ || a₂
      | ⟨1, _⟩ => a₁ || b₂
      | ⟨2, _⟩ => b₁ || a₂
      | ⟨3, _⟩ => b₁ || b₂ := by
  fin_cases k <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

noncomputable def W_table (J : FinDist (Fin 4 × Fin 4)) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4, J.H (fun p => crossBit k p.1 p.2)



variable {n : ℕ}

noncomputable def unionDist (μ : FinDist (Word n)) : FinDist (Word n) :=
  (μ.prod μ).map (fun p => bitOr p.1 p.2)

lemma unionDist_p (μ : FinDist (Word n)) (z : Word n) :
    (unionDist μ).p z = ∑ x : Word n, ∑ y : Word n, if bitOr x y = z then μ.p x * μ.p y else 0 := by
  simp only [unionDist, FinDist.map, FinDist.prod, Fintype.sum_prod_type]

lemma prod_eq_zero_of_union_eq_zero (μ : FinDist (Word n)) {x y : Word n}
    (hz : (unionDist μ).p (bitOr x y) = 0) : μ.p x * μ.p y = 0 := by
  have hle : μ.p x * μ.p y ≤ (unionDist μ).p (bitOr x y) := by
    rw [unionDist_p]
    have h1 : μ.p x * μ.p y ≤ ∑ y' : Word n, if bitOr x y' = bitOr x y then μ.p x * μ.p y' else 0 := by
      calc μ.p x * μ.p y = (if bitOr x y = bitOr x y then μ.p x * μ.p y else 0) := by simp
        _ ≤ _ := Finset.single_le_sum
            (f := fun y' => if bitOr x y' = bitOr x y then μ.p x * μ.p y' else 0)
            (fun y' _ => by split_ifs; exact mul_nonneg (μ.nonneg x) (μ.nonneg y'); exact le_rfl)
            (Finset.mem_univ y)
    have h2 : (∑ y' : Word n, if bitOr x y' = bitOr x y then μ.p x * μ.p y' else 0) ≤
        ∑ x' : Word n, ∑ y' : Word n, if bitOr x' y' = bitOr x y then μ.p x' * μ.p y' else 0 :=
      Finset.single_le_sum
        (f := fun x' => ∑ y' : Word n, if bitOr x' y' = bitOr x y then μ.p x' * μ.p y' else 0)
        (fun x' _ => Finset.sum_nonneg fun y' _ => by
          split_ifs; exact mul_nonneg (μ.nonneg x') (μ.nonneg y'); exact le_rfl)
        (Finset.mem_univ x)
    exact h1.trans h2
  have hnn : 0 ≤ μ.p x * μ.p y := mul_nonneg (μ.nonneg x) (μ.nonneg y)
  linarith

noncomputable def resampDist (μ : FinDist (Word n)) : FinDist (Quad n) where
  p ω :=
    let z := bitOr ω.1 ω.2.1
    if z = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (unionDist μ).p z then
      (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z
    else 0
  nonneg ω := by
    dsimp only
    split_ifs with h
    · exact div_nonneg (mul_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _))
        (mul_nonneg (μ.nonneg _) (μ.nonneg _))) h.2.le
    · exact le_rfl
  sum_eq_one := by
    have hsplit : ∀ ω : Quad n,
        (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (unionDist μ).p (bitOr ω.1 ω.2.1) then
          (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p (bitOr ω.1 ω.2.1)
        else 0) =
        ∑ z : Word n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z
        else 0 := by
      intro ω
      have h1 : ∀ z : Word n,
          (if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
            (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z else 0) =
          (if z = bitOr ω.1 ω.2.1 then
            (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (unionDist μ).p (bitOr ω.1 ω.2.1) then
              (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p (bitOr ω.1 ω.2.1) else 0)
          else 0) := by
        intro z
        by_cases hz : z = bitOr ω.1 ω.2.1
        · subst hz; simp [eq_comm]
        · have hz' : ¬ bitOr ω.1 ω.2.1 = z := fun h => hz h.symm
          simp [hz, hz']
      simp_rw [h1]
      simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hfib : ∀ z : Word n,
        (∑ ω : Quad n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z else 0) =
        (unionDist μ).p z := by
      intro z
      by_cases hz : 0 < (unionDist μ).p z
      · simp only [hz, and_true]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hfac : ∀ x₁ y₁ x₂ y₂ : Word n,
            (if bitOr x₁ y₁ = z ∧ bitOr x₂ y₂ = z then
              (μ.p x₁ * μ.p y₁) * (μ.p x₂ * μ.p y₂) / (unionDist μ).p z else 0) =
            (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / (unionDist μ).p z) := by
          intro x₁ y₁ x₂ y₂
          by_cases h1 : bitOr x₁ y₁ = z <;> by_cases h2 : bitOr x₂ y₂ = z <;> simp [h1, h2]
          ring
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div, ← unionDist_p]
        have h1 : ∑ x₁ : Word n, ∑ y₁ : Word n,
            (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) * ((unionDist μ).p z / (unionDist μ).p z) =
            (∑ x₁ : Word n, ∑ y₁ : Word n, if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((unionDist μ).p z / (unionDist μ).p z) := by
          simp_rw [← Finset.sum_mul]
        rw [h1, ← unionDist_p, div_self hz.ne', mul_one]
      · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
        exact (le_antisymm (le_of_not_gt hz) ((unionDist μ).nonneg z)).symm
    simp_rw [hfib]
    exact (unionDist μ).sum_eq_one

lemma resampDist_support_compat (μ : FinDist (Word n)) {ω : Quad n}
    (hω : 0 < (resampDist μ).p ω) : bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 := by
  by_contra hne
  simp only [resampDist, hne, false_and, ↓reduceIte] at hω
  exact lt_irrefl 0 hω

lemma resampDist_map_ret1 (μ : FinDist (Word n)) :
    (resampDist μ).map (fun ω => (ω.1, ω.2.1)) = μ.prod μ := by
  ext ⟨x₁, y₁⟩
  simp only [FinDist.map, resampDist, FinDist.prod]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ a b c d : Word n,
      (if (a, b) = (x₁, y₁) then
        if bitOr a b = bitOr c d ∧ 0 < (unionDist μ).p (bitOr a b) then
          (μ.p a * μ.p b) * (μ.p c * μ.p d) / (unionDist μ).p (bitOr a b)
        else 0
      else 0) =
      if a = x₁ then if b = y₁ then
        if bitOr x₁ y₁ = bitOr c d ∧ 0 < (unionDist μ).p (bitOr x₁ y₁) then
          (μ.p x₁ * μ.p y₁) * (μ.p c * μ.p d) / (unionDist μ).p (bitOr x₁ y₁)
        else 0
      else 0 else 0 := by
    intro a b c d
    by_cases ha : a = x₁ <;> by_cases hb : b = y₁
    · subst ha; subst hb; simp
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp_rw [h1]
  have hcollapse : ∀ (g : Word n → Word n → ℝ),
      (∑ a : Word n, ∑ b : Word n, ∑ c : Word n, ∑ d : Word n,
        if a = x₁ then if b = y₁ then g c d else 0 else 0) =
      ∑ c : Word n, ∑ d : Word n, g c d := by
    intro g
    have s1 : ∀ a : Word n,
        (∑ b : Word n, ∑ c : Word n, ∑ d : Word n,
          if a = x₁ then if b = y₁ then g c d else 0 else 0) =
        if a = x₁ then ∑ c : Word n, ∑ d : Word n, g c d else 0 := by
      intro a
      split_ifs
      · have s2 : ∀ b : Word n,
            (∑ c : Word n, ∑ d : Word n, if b = y₁ then g c d else 0) =
            if b = y₁ then ∑ c : Word n, ∑ d : Word n, g c d else 0 := by
          intro b; split_ifs <;> simp
        simp_rw [s2]; simp
      · simp
    simp_rw [s1]; simp
  rw [hcollapse]
  by_cases hz : 0 < (unionDist μ).p (bitOr x₁ y₁)
  · simp only [hz, and_true]
    have hfac : ∀ c d : Word n,
        (if bitOr x₁ y₁ = bitOr c d then
          (μ.p x₁ * μ.p y₁) * (μ.p c * μ.p d) / (unionDist μ).p (bitOr x₁ y₁) else 0) =
        (μ.p x₁ * μ.p y₁) * ((if bitOr c d = bitOr x₁ y₁ then μ.p c * μ.p d else 0) /
          (unionDist μ).p (bitOr x₁ y₁)) := by
      intro c d; by_cases h : bitOr c d = bitOr x₁ y₁
      · simp [h]; ring
      · have h' : ¬ bitOr x₁ y₁ = bitOr c d := fun he => h he.symm
        simp [h, h']
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div, ← unionDist_p, div_self hz.ne', mul_one]
  · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
    have hz0 : (unionDist μ).p (bitOr x₁ y₁) = 0 :=
      le_antisymm (le_of_not_gt hz) ((unionDist μ).nonneg _)
    exact (prod_eq_zero_of_union_eq_zero μ hz0).symm

lemma resampDist_swap_returns_p (μ : FinDist (Word n)) (ω : Quad n) :
    (resampDist μ).p (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1) = (resampDist μ).p ω := by
  simp only [resampDist]
  by_cases h : bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2
  · simp only [h, true_and, eq_comm]
    split_ifs <;> ring
  · have h' : ¬ bitOr ω.2.2.1 ω.2.2.2 = bitOr ω.1 ω.2.1 := fun he => h he.symm
    simp [h, h']

lemma resampDist_swap_ret1_p (μ : FinDist (Word n)) (ω : Quad n) :
    (resampDist μ).p (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2) = (resampDist μ).p ω := by
  simp only [resampDist, bitOr_comm ω.2.1 ω.1]
  split_ifs <;> ring

lemma resampDist_swap_ret2_p (μ : FinDist (Word n)) (ω : Quad n) :
    (resampDist μ).p (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1) = (resampDist μ).p ω := by
  simp only [resampDist, bitOr_comm ω.2.2.2 ω.2.2.1]
  split_ifs <;> ring

lemma resampDist_map_ret2 (μ : FinDist (Word n)) :
    (resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2)) = μ.prod μ := by
  let e : Quad n ≃ Quad n :=
    { toFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      invFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hinv : (resampDist μ).map e = resampDist μ := by
    ext ω
    simp only [FinDist.map]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact resampDist_swap_returns_p μ ω
  calc (resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2))
      = ((resampDist μ).map e).map (fun ω => (ω.1, ω.2.1)) := by
          rw [FinDist.map_comp]; rfl
    _ = (resampDist μ).map (fun ω => (ω.1, ω.2.1)) := by rw [hinv]
    _ = μ.prod μ := resampDist_map_ret1 μ

lemma resampDist_map_union (μ : FinDist (Word n)) :
    (resampDist μ).map (fun ω => bitOr ω.1 ω.2.1) = unionDist μ := by
  calc (resampDist μ).map (fun ω => bitOr ω.1 ω.2.1)
      = ((resampDist μ).map (fun ω => (ω.1, ω.2.1))).map (fun p => bitOr p.1 p.2) := by
          rw [FinDist.map_comp]; rfl
    _ = unionDist μ := by rw [resampDist_map_ret1]; rfl

def crossUnion (k : Fin 4) (ω : Quad n) : Word n :=
  match k with
  | ⟨0, _⟩ => bitOr ω.1 ω.2.2.1
  | ⟨1, _⟩ => bitOr ω.1 ω.2.2.2
  | ⟨2, _⟩ => bitOr ω.2.1 ω.2.2.1
  | ⟨3, _⟩ => bitOr ω.2.1 ω.2.2.2

lemma resampDist_map_crossUnion (μ : FinDist (Word n)) (k : Fin 4) :
    (resampDist μ).map (crossUnion k) = (resampDist μ).map (crossUnion 0) := by
  have hmap_equiv : ∀ (e : Quad n ≃ Quad n), (∀ ω, (resampDist μ).p (e.symm ω) = (resampDist μ).p ω) →
      (resampDist μ).map e = resampDist μ := by
    intro e he
    ext ω
    simp only [FinDist.map]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact he ω
  fin_cases k
  · rfl
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1)
        invFun := fun ω => (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e (resampDist_swap_ret2_p μ)
    calc (resampDist μ).map (crossUnion 1)
        = ((resampDist μ).map e).map (crossUnion 0) := by rw [FinDist.map_comp]; rfl
      _ = (resampDist μ).map (crossUnion 0) := by rw [hinv]
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)
        invFun := fun ω => (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e (resampDist_swap_ret1_p μ)
    calc (resampDist μ).map (crossUnion 2)
        = ((resampDist μ).map e).map (crossUnion 0) := by rw [FinDist.map_comp]; rfl
      _ = (resampDist μ).map (crossUnion 0) := by rw [hinv]
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        invFun := fun ω => (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e fun ω => by
      simpa [e] using (resampDist_swap_ret2_p μ (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)).trans
        (resampDist_swap_ret1_p μ ω)
    calc (resampDist μ).map (crossUnion 3)
        = ((resampDist μ).map e).map (crossUnion 0) := by rw [FinDist.map_comp]; rfl
      _ = (resampDist μ).map (crossUnion 0) := by rw [hinv]

end FranklUnionClosedEntropy
