module
public import ExpandersDiscrepancyAndTucker.EvtMass

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

variable (G : Net V) (p : V → ℝ)

theorem rebuildRatio (f : Finset V → ℝ) {b : ℝ} (hb : 0 < b)
    (R B : Finset V) (hd : Disjoint R B)
    (step : ∀ j ∈ R, ∀ T ⊆ B ∪ R, j ∉ T → b * f T < f (insert j T)) :
    b ^ #R * f B ≤ f (B ∪ R) ∧
      (R.Nonempty → b ^ #R * f B < f (B ∪ R)) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    obtain ⟨hib, hd⟩ := disjoint_insert_left.1 hd
    have hs : B ∪ R ⊆ B ∪ insert i R := union_subset_union_right (subset_insert ..)
    have k := ih hd (fun j hj T hT => step j (mem_insert_of_mem hj) T (hT.trans hs))
    have l := step i (mem_insert_self ..) (B ∪ R) hs (by simp [hib,hi])
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc,
      show B ∪ insert i R = insert i (B ∪ R) by ext; simp]
    have u := (mul_le_mul_of_nonneg_left k.1 hb.le).trans_lt l
    exact ⟨u.le,fun _ => u⟩

theorem ratioTest {b : ℝ} {d : ℕ} (hb : 0 < b) (hlt : b < 1)
    (hd : ∀ i, #(G.adj i) ≤ d + 1)
    (hp : ∀ i, p i < 1 - b)
    (hp' : ∀ i, p i ≤ (1 - b) * b ^ d) (hp'' : ∀ i, p i ≤ b ^ (d+1))
    (S : Finset V) : 0 < poly G p S := by
  suffices h : 0 < poly G p S ∧
      ∀ i ∈ S, #(S ∩ G.adj i) ≤ d → b * poly G p (S.erase i) < poly G p S from h.1
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have one (i : V) (hi : i ∈ S) :
        0 < poly G p S ∧ (#(S ∩ G.adj i) ≤ d → b * poly G p (S.erase i) < poly G p S) := by
      let B := S.erase i \ G.adj i
      let R := S ∩ G.adj i
      have he : B ∪ R = S.erase i := by
        unfold B R
        ext j
        simp
        have := G.self i
        grind
      have hdis : Disjoint R B := by
        unfold B R
        simp [disjoint_left]
        grind
      have hb0 := (ih B (Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hi))).1
      have hr : #R ≤ d+1 := (card_le_card inter_subset_right).trans (hd _)
      have key := rebuildRatio (poly G p) hb R B hdis (by
        intro j hj T hT hjt
        rw [he] at hT
        have hsub : insert j T ⊆ S.erase i := by
          apply insert_subset _ hT
          have hx := mem_inter.1 hj
          exact mem_erase.2 ⟨fun e => G.self i (e ▸ hx.2), hx.1⟩
        have hrec := (ih _ (Finset.ssubset_of_subset_of_ssubset hsub (erase_ssubset hi))).2
          j (mem_insert_self ..)
        rw [erase_insert hjt] at hrec
        apply hrec
        have hc : (insert j T ∩ G.adj j) ⊂ G.adj j := by
          apply (ssubset_iff_of_subset inter_subset_right).2
          exact ⟨i, G.symm (mem_inter.1 hj).2, fun e =>
            notMem_erase i S (hsub (mem_inter.1 e).1)⟩
        have h1 := card_lt_card hc
        have h2 := hd j
        omega)
      rw [he] at key
      have recu := poly_insert G p (notMem_erase i S)
      rw [insert_erase hi] at recu
      change poly G p S = poly G p (S.erase i) - p i * poly G p B at recu
      rw [recu]
      rcases R.eq_empty_or_nonempty with hR | hR
      · rw [hR,union_empty] at he
        rw [he] at hb0 ⊢
        have hlt' := mul_lt_mul_of_pos_right (hp i) hb0
        constructor
        · nlinarith [mul_pos hb hb0]
        · intro _; nlinarith
      have hs := key.2 hR
      constructor
      · apply sub_pos.2
        refine lt_of_le_of_lt ?_ hs
        exact mul_le_mul_of_nonneg_right
          ((hp'' i).trans (pow_le_pow_of_le_one hb.le hlt.le hr)) hb0.le
      · intro hd'
        have hv : p i ≤ (1-b) * b^#R :=
          (hp' i).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hb.le hlt.le hd') (sub_pos.2 hlt).le)
        have hc := mul_lt_mul_of_pos_left hs (sub_pos.2 hlt)
        nlinarith [mul_le_mul_of_nonneg_right hv hb0.le]
    constructor
    · rcases S.eq_empty_or_nonempty with he | ⟨i,hi⟩
      · simp [he]
      · exact (one i hi).1
    · exact fun i hi => (one i hi).2

theorem degreeOne (hd : ∀ i, #(G.adj i) ≤ 1) (hp : ∀ i, p i < 1 / 2)
    (S : Finset V) : 0 < poly G p S := by
  apply ratioTest G p (b := 1/2) (d := 0) (by norm_num) (by norm_num) hd
  all_goals intro i; norm_num; linarith [hp i]

theorem degreeZero (hd : ∀ i, #(G.adj i) = 0) (hp : ∀ i, p i < 1)
    (S : Finset V) : 0 < poly G p S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [poly_insert G p hi, card_eq_zero.1 (hd i), sdiff_empty]
    nlinarith [mul_pos (sub_pos.2 (hp i)) ih]

def critical (D : ℕ) : ℝ := ((D : ℝ) - 1) ^ (D-1) / (D : ℝ) ^ D

theorem degreeThreshold {D : ℕ} (hD : 2 ≤ D)
    (hd : ∀ i, #(G.adj i) ≤ D) (hp : ∀ i, p i ≤ critical D)
    (S : Finset V) : 0 < poly G p S := by
  have h : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hp0 : (0 : ℝ) < D := by linarith
  let b := ((D : ℝ) - 1) / D
  have hb : 0 < b := div_pos (by linarith) hp0
  have hlt : b < 1 := (div_lt_one hp0).2 (by linarith)
  have hd' : D - 1 + 1 = D := by omega
  have he : critical D = (1 - b) * b ^ (D-1) := by
    unfold critical b
    rw [div_pow, show (D : ℝ)^D = (D : ℝ)^(D-1) * D from
      (congrArg (fun n => (D : ℝ)^n) hd'.symm).trans (pow_succ ..)]
    field_simp
    ring
  have hu : 1-b ≤ b := by unfold b; field_simp; linarith
  refine ratioTest G p (d := D-1) hb hlt (by simpa [hd']) ?_ ?_ ?_ S
  · intro i
    refine (hp i).trans_lt ?_
    rw [he]
    exact mul_lt_of_lt_one_right (sub_pos.2 hlt)
      (pow_lt_one₀ hb.le hlt (by omega))
  · exact fun i => (hp i).trans he.le
  · intro i
    refine (hp i).trans ?_
    rw [he, pow_succ']
    exact mul_le_mul_of_nonneg_right hu (by positivity)

end ExpandersDiscrepancyAndTucker.Events
