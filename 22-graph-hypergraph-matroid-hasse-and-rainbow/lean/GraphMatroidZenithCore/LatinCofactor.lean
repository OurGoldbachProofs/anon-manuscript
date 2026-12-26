import GraphMatroidZenithCore.LatinBlocks

/-! A second fixed row excludes an equivariant nonzero term in any marked minor. -/

namespace GraphMatroidZenith
open Finset Matrix
noncomputable section

variable {p k m : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

def latinCycle (m : ℕ) (v : LongStep p k) (t : ZMod p) : Equiv.Perm (LatinIndex p k m) :=
  latinMove m (fun j => t * v j)

theorem latinCycle_one (v : LongStep p k) : latinCycle m v 1 = latinMove m v := by
  simp [latinCycle]

theorem latinCycle_zero (v : LongStep p k) : latinCycle m v 0 = 1 := by
  unfold latinCycle
  simp only [zero_mul]
  exact latinMove_zero

theorem latinCycle_add (v : LongStep p k) (t u : ZMod p) :
    latinCycle m v (t+u) = latinCycle m v t * latinCycle m v u := by
  rw [latinCycle, latinCycle, latinCycle, ← latinMove_add]
  congr 1
  ext i
  simp [add_mul]

def latinConj (g : LongRot p k) (t : ZMod p) (σ : Equiv.Perm I) : Equiv.Perm I :=
  latinCycle m g.1 t * σ * (latinCycle m g.2 t)⁻¹

theorem latinConj_zero (g : LongRot p k) (σ : Equiv.Perm I) : latinConj g 0 σ = σ := by
  simp [latinConj, latinCycle_zero]

theorem latinConj_add (g : LongRot p k) (t u : ZMod p) (σ : Equiv.Perm I) :
    latinConj g (t+u) σ = latinConj g t (latinConj g u σ) := by
  simp only [latinConj, latinCycle_add, mul_inv_rev, mul_assoc]

theorem latinConj_invariant {M : Matrix I I ℤ} {g : LongRot p k} (hp : 5 ≤ p)
    (hM : ∀ i j, M (latinMove m g.1 i) (latinMove m g.2 j) = M i j)
    (t : ZMod p) (σ : Equiv.Perm I) :
    ((latinConj g t σ).sign : ℤ) * (∏ j, M (latinConj g t σ j) j) =
      (σ.sign : ℤ) * ∏ j, M (σ j) j := by
  have hs : (latinConj g t σ).sign = σ.sign := by
    simp [latinConj, latinCycle, latinMove_sign hp]
  rw [hs]
  congr 1
  apply (Equiv.prod_comp (latinCycle m g.2 t) _).symm.trans
  apply prod_congr rfl
  intro j _
  simp only [latinConj, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have ht (n : ℕ) : M ((latinMove m g.1 ^ n) (σ j)) ((latinMove m g.2 ^ n) j) =
      M (σ j) j := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hM, ih]
  simpa only [← latinMove_mul, ZMod.natCast_zmod_val, latinCycle] using ht t.val

theorem latinCyclicSum {X : Type*} [Fintype X] (act : ZMod p → X → X) (w : X → ℤ)
    (hz : ∀ x, act 0 x = x) (ha : ∀ g h x, act (g+h) x = act g (act h x))
    (hw : ∀ g x, w (act g x) = w x)
    (ht : ∀ x, act 1 x = x → w x = 0) : (p : ℤ) ∣ ∑ x, w x := by
  apply latinByOrbit act _ _ hz ha hw
  intro x S hS n he
  rw [ZMod.card] at he
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp (show n ∣ p from ⟨_,he.symm⟩) with hn|hn
  · rw [hn, one_mul] at he
    have ht' : S = ⊤ := by
      apply S.eq_top_of_card_eq
      rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
      exact he
    rw [ht x ((hS 1).mp (by rw [ht']; trivial)), mul_zero]
    exact dvd_zero _
  · rw [hn]
    exact dvd_mul_right _ _

theorem latinCofactor_cycle {M : Matrix I I ℤ} {g : LongRot p k} (hp : 5 ≤ p)
    (hM : ∀ i j, M (latinMove m g.1 i) (latinMove m g.2 j) = M i j)
    {a b : I} (ha : latinMove m g.1 a = a) (hb : latinMove m g.2 b = b)
    (hzero : ∃ i, i ≠ a ∧ latinMove m g.1 i = i ∧
      ∀ j, latinMove m g.2 j = j → M i j = 0) :
    (p : ℤ) ∣ M.adjugate b a := by
  let A := M.updateRow a (Pi.single b 1)
  have hA (i j : I) : A (latinMove m g.1 i) (latinMove m g.2 j) = A i j := by
    have hi : latinMove m g.1 i = a ↔ i = a := by
      exact (iff_of_eq (congrArg (fun z => latinMove m g.1 i = z) ha.symm)).trans (Equiv.apply_eq_iff_eq _)
    have hj : latinMove m g.2 j = b ↔ j = b :=
      (iff_of_eq (congrArg (fun z => latinMove m g.2 j = z) hb.symm)).trans (Equiv.apply_eq_iff_eq _)
    simp only [A, updateRow_apply, Pi.single_apply, hi, hj, hM]
  rw [adjugate_apply, det_apply']
  simp only [Int.cast_id]
  apply latinCyclicSum (latinConj g) _ (latinConj_zero g) (latinConj_add g)
    (latinConj_invariant hp hA)
  intro σ hσ
  obtain ⟨i,hi,hi',hz⟩ := hzero
  have h : latinMove m g.2 (σ.symm i) = σ.symm i := by
    have he := Equiv.congr_fun hσ (latinMove m g.2 (σ.symm i))
    simp only [latinConj, latinCycle_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, hi'] at he
    exact σ.injective (by rw [← he, Equiv.apply_symm_apply])
  have hu : A (σ (σ.symm i)) (σ.symm i) = 0 := by
    rw [Equiv.apply_symm_apply]
    simp [A, hi, hz _ h]
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (σ.symm i)) hu)

theorem latinCorner_minor {D C : LatinBoard I} {g : LongRot p k} (hp : 5 ≤ p)
    (hm : m < p) (hm' : 2 ≤ m) (hD : LatinFixed g D) (hC : LatinFixed g C)
    (hreg : LatinRegular m C) (hdis : ∀ e, D e + C e ≤ 1) (hg : ∀ b, g.1 b ≠ 0)
    {a b : I} (ha : latinMove m g.1 a = a) (hb : latinMove m g.2 b = b) :
    (p : ℤ) ∣ (latinMatrix ℤ D).adjugate b a := by
  apply latinCofactor_cycle hp _ ha hb
  · let i : Fin m := ⟨0,by omega⟩
    let k : Fin m := ⟨1,by omega⟩
    have hik : (Sum.inr i : I) ≠ Sum.inr k := by
      intro h
      exact (show (0 : ℕ) ≠ 1 by decide) (congrArg Fin.val (Sum.inr.inj h))
    have hex : ∃ l : Fin m, (Sum.inr l : I) ≠ a := by
      by_cases hi : Sum.inr i = a
      · exact ⟨k,hi ▸ hik.symm⟩
      · exact ⟨i,hi⟩
    obtain ⟨l,hl⟩ := hex
    refine ⟨Sum.inr l,hl,rfl,?_⟩
    intro j hj
    have h := hdis (Sum.inr l,j)
    rw [latinCorner hC hreg hm hg l hj] at h
    simp [latinMatrix, show D (Sum.inr l,j) = 0 by omega]
  · intro i j
    simp [latinMatrix, hD i j]

end
end GraphMatroidZenith
