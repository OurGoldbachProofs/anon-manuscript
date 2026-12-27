import TutteFlowBoundaryPotentialSystems.TfbTwoTrees
import TutteFlowBoundaryPotentialSystems.TfbBonds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Many


def threshold (k : ℕ) : ℕ := if k = 3 then 14 else if k = 5 then 20 else 4*k-1

theorem edge_inequality {k a b : ℕ} (h : 5 ≤ k) (odd : Odd k) (x : 2*k-2 ≤ a)
    (y : 2*k-2 ≤ b) (s : threshold k + 2 ≤ a+b) :
    (k:ℚ) / a + (k:ℚ) / b ≤ 1 := by
  have small {a b : ℕ} (lo : 2*k - 2 ≤ a) (hi : a < 2*k)
      (big : threshold k + 2 ≤ a+b) : k*b + k*a ≤ a*b := by
    have lower : 4*k + 1 ≤ a+b := by unfold threshold at big; split_ifs at big <;> omega
    rcases (show a = 2*k-2 ∨ a = 2*k-1 by omega) with eq|eq
    · by_cases hk : k = 5
      · subst k
        norm_num [threshold] at eq big
        subst a
        omega
      have more : 7 ≤ k := by obtain ⟨n,hn⟩ := odd; omega
      have ab : a+2 = 2*k := by omega
      nlinarith only [show (k-2+2:ℕ) = k by omega, more, ab,
        Nat.mul_le_mul_left (k-2) (show 2*k+3 ≤ b by omega)]
    · have ab : a+1 = 2*k := by omega
      nlinarith only [show (k-1+1:ℕ) = k by omega, h, ab,
        Nat.mul_le_mul_left (k-1) (show 2*k+2 ≤ b by omega)]
  have q : k*b + k*a ≤ a*b := by
    by_cases l : a < 2*k
    · exact small x l s
    by_cases r : b < 2*k
    · rw [add_comm, mul_comm a b]
      exact small y r (by omega)
    nlinarith only [Nat.mul_le_mul_right b (le_of_not_gt l),Nat.mul_le_mul_left a (le_of_not_gt r)]
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  field_simp
  rw [mul_add]
  exact_mod_cast q

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]
  (G : Network V E) (p : V → I)

def cell (p : V → I) (i : I) := Finset.univ.filter fun v => p v = i

theorem cell_lower {k : ℕ} (hc : EdgeConnected G k) (onto : Function.Surjective p)
    (large : 1 < Fintype.card I) (i : I) : k ≤ (rim G (cell p i)).card := by
  have eq : cut G (fun v => decide (p v = i)) = (rim G (cell p i)).card := by
    unfold cut rim
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp [cell, decide_eq_decide, ite_not]
  rw [← eq]
  obtain ⟨v,hv⟩ := onto i
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card large i
  obtain ⟨w,hw⟩ := onto j
  exact hc _ ⟨v, by simp [hv]⟩ ⟨w, by simp [hw,hj]⟩

theorem sum_price (f : I → ℚ)
    (cap : ∀ e, p (G.src e) ≠ p (G.tgt e) → f (p (G.src e)) + f (p (G.tgt e)) ≤ 1) :
    ∑ i, ((rim G (cell p i)).card:ℚ) * f i ≤
      (crossings (fun e => {G.src e,G.tgt e}) p : ℚ) := by
  classical
  have expand (i : I) : ((rim G (cell p i)).card:ℚ) * f i =
      ∑ e, if e ∈ rim G (cell p i) then f i else 0 := by simp
  simp only [expand, Packing.count_crossings,Finset.card_filter,Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h : p (G.src e) = p (G.tgt e)
  · simp [rim,cell,h]
  have a (i : I) : (if e ∈ rim G (cell p i) then f i else 0) =
      (if p (G.src e) = i then f i else 0) + (if p (G.tgt e) = i then f i else 0) := by
    simp only [rim,cell,Finset.mem_filter,Finset.mem_univ,true_and]
    split_ifs <;> grind
  simpa [a,Finset.sum_add_distrib,h] using cap e h


variable {G p} {k : ℕ}

theorem outside_pair (hc : EdgeConnected G (2*k-2)) (hk : 5 ≤ k)
    (onto : Function.Surjective p) (large : 4 ≤ Fintype.card I)
    (i j : I) (ne : i ≠ j)
    (hit : ∀ e, p (G.src e) ≠ p (G.tgt e) →
      p (G.src e) ∈ ({i,j} : Finset I) ∨ p (G.tgt e) ∈ ({i,j} : Finset I)) :
    k * (Fintype.card I - 1) ≤ crossings (fun e => {G.src e,G.tgt e}) p := by
  let f (u : I) : ℚ := if u ∈ ({i,j} : Finset I) then 0 else 1
  have price := sum_price G p f (by
    intro e h
    have := hit e h
    unfold f
    split_ifs <;> first | tauto | norm_num)
  let S := ({i,j} : Finset I)ᶜ
  have eq : S.card = Fintype.card I - 2 := by simp [S,Finset.card_compl,ne,Nat.sub_sub]
  have sz : (2*k-2) * (Fintype.card I - 2) ≤ crossings (fun e => {G.src e,G.tgt e}) p := by
    have b : (∑ u ∈ S, (rim G (cell p u)).card : ℕ) ≤ crossings (fun e => {G.src e,G.tgt e}) p := by
      have h : (∑ u ∈ S, ((rim G (cell p u)).card : ℚ)) ≤
          (crossings (fun e => {G.src e,G.tgt e}) p : ℚ) := by
        refine le_trans (le_of_eq ?_) price
        have he : S = Finset.univ.filter (fun x => x ∉ ({i,j} : Finset I)) := by ext; simp [S]
        rw [he,Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : u ∈ ({i,j} : Finset I) <;> simp only [f,h,↓reduceIte,not_true_eq_false,
          not_false_eq_true,mul_zero,mul_one]
      exact_mod_cast h
    exact le_trans (by simpa only [Finset.sum_const,smul_eq_mul,eq,mul_comm] using
      (Finset.sum_le_sum (s := S) fun u _ => cell_lower G p hc onto (by omega) u)) b
  apply le_trans _ sz
  have a : 2*k-2 = k+(k-2) := by omega
  rw [a,add_mul,show Fintype.card I - 1 = Fintype.card I - 2 + 1 by omega,mul_add,mul_one]
  have b := Nat.mul_le_mul_left (k-2) (show 2 ≤ Fintype.card I - 2 by omega)
  omega


theorem parts_bound (hc : EdgeConnected G (2*k-2)) (hk : 5 ≤ k) (odd : Odd k)
    (gap : Gap G 0 (threshold k)) (onto : Function.Surjective p) :
    k * (Fintype.card I - 1) ≤ crossings (fun e => {G.src e,G.tgt e}) p := by
  classical
  by_cases tiny : Fintype.card I ≤ 1
  · simp [show Fintype.card I - 1 = 0 by omega]
  let d (i : I) := (rim G (cell p i)).card
  have lo : ∀ i, 2*k-2 ≤ d i := cell_lower G p hc onto (by omega)
  by_cases few : Fintype.card I ≤ k
  · have u := sum_price G p (fun _ => 1/2) (by intros; norm_num)
    have base := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (show ((2*k-2:ℕ):ℚ) ≤ d i by exact_mod_cast lo i)
        (by norm_num : (0:ℚ) ≤ 1/2)
    have h := base.trans u
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_sub (by omega : 2 ≤ 2*k)] at h
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    have m : (k:ℚ) * ((Fintype.card I:ℚ) - 1) ≤ (crossings (fun e => {G.src e,G.tgt e}) p : ℚ) := by
      have l : (Fintype.card I:ℚ) ≤ k := by exact_mod_cast few
      linarith only [l,h]
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (by omega : 1 ≤ Fintype.card I)] at m
    exact_mod_cast m
  by_cases small : ∃ e, p (G.src e) ≠ p (G.tgt e) ∧
      d (p (G.src e)) + d (p (G.tgt e)) < threshold k + 2
  · obtain ⟨e,ne,bad⟩ := small
    let i := p (G.src e)
    let j := p (G.tgt e)
    let S := cell p i ∪ cell p j
    refine outside_pair hc hk onto (by omega) i j ne fun a cross => ?_
    by_contra hn
    have ess : Essential G S := by
      refine ⟨⟨e,?_⟩,⟨a,?_⟩⟩
      · have ds : G.src e ≠ G.tgt e := fun h => ne (congrArg p h)
        simp [S,i,j,spanEdges,cell,ds]
      · simp only [S,spanEdges,cell,Finset.mem_filter,Finset.mem_compl,Finset.mem_union,
          Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton] at hn ⊢
        grind
    obtain ⟨Y,hy,ys⟩ := extract_bond (edge_monotone G hc (by omega)) S ess
    have hs := (gap Y hy (Nat.zero_le _)).trans ys
    have inc : rim G S ⊆ (rim G (cell p i)).erase e ∪ (rim G (cell p j)).erase e := by
      intro f hf
      simp only [rim,cell,S,i,j,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,
        Finset.mem_erase] at hf ⊢
      grind
    have card := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have hi : e ∈ rim G (cell p i) := by simp [rim,cell,i,Ne.symm ne]
    have hj : e ∈ rim G (cell p j) := by simp [rim,cell,j,ne]
    rw [Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hj] at card
    change d i + d j < _ at bad
    have := lo i
    have := lo j
    unfold d at *
    omega
  have price := sum_price G p (fun i => (k:ℚ) / d i) (by
    intro e h
    exact edge_inequality hk odd (lo _) (lo _) (le_of_not_gt fun lt => small ⟨e,h,lt⟩))
  have q (i : I) : (d i:ℚ) * (k / (d i:ℚ)) = k := by
    have a : 0 < d i := by have := lo i; omega
    field_simp
  change (∑ i, (d i:ℚ) * _) ≤ _ at price
  simp only [q,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at price
  apply le_trans (Nat.mul_le_mul_left k (Nat.sub_le _ _))
  rw [Nat.mul_comm]
  exact_mod_cast price

theorem tree_bound (hc : EdgeConnected G (2*k-2)) (hk : 5 ≤ k) (odd : Odd k)
    (gap : Gap G 0 (threshold k)) :
    PartitionBound (fun e => {G.src e,G.tgt e}) k := by
  classical
  intro J _ f sur
  exact parts_bound hc hk odd gap sur

end Tfb.Many
