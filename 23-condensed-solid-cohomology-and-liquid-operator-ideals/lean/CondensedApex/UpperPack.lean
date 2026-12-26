import CondensedApex.UpperVote

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {P Q : J → ℝ} {A B : ℝ}

variable [DecidableEq I]

def direction (a b c : I) (e : Fin 4) (i : I) : ℝ :=
  if e=1 ∧ i=a ∨ e=2 ∧ i=b ∨ e=3 ∧ i=c then -1 else 1

lemma direction_norm (a b c : I) (e : Fin 4) (i : I) : |direction a b c e i| = 1 := by
  unfold direction
  split <;> norm_num

def error (u x : I → ℝ) (p : Finset I) (a b c : I) (d : Fin 4 → ℝ) (e : Fin 4) :=
  ∑ i ∈ p, |x i-d e*(direction a b c e i*u i)|

lemma exact_vote {a b c : I} {x : I → ℝ} {W L K : ℝ}
    (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (h : Vote (u a) (u b) (u c) (x a) (x b) (x c) W L K) :
    ∃ d : Fin 4 → ℝ, ∑ e, (root (W+error u x {a,b,c} a b c d e)+L*|d e|) ≤ K := by
  obtain ⟨i,j,k,l,h⟩ := h
  refine ⟨![i,j,k,l],?_⟩
  simp [Fin.sum_univ_succ,error,direction,ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc,
    ← add_assoc,sub_neg_eq_add]
  linarith only [h]

lemma group_buy (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hM : ∀ i j, |M i j| ≤ u i)
    {a b c : I} (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (hp : p = {a,b,c}) (hs : p ⊆ s)
    (hcost : ∀ V, 0 ≤ V → root (mass u p*V) ≤ A+B*V)
    (hfee : ∀ j ∈ t, root (v j)*P j = B*v j)
    (hvote : ∀ j ∈ t, Vote (u a) (u b) (u c) (M a j) (M b j) (M c j)
      (mass u (s \ p)) (P j) (Q j)) :
    Fits (block φ M z s t) (A+(∑ j ∈ t, root (v j)*Q j)/4) := by
  have hh (j) (hj : j ∈ t) : ∃ d : Fin 4 → ℝ,
      ∑ e, (root (mass u (s \ p)+error u (fun i => M i j) p a b c d e)+P j*|d e|) ≤ Q j := by
    simpa only [hp] using exact_vote (x := fun i => M i j) ha hb hc (hvote j hj)
  choose! d hd using hh
  let f := fun e : Fin 4 => ∑ i ∈ p, (direction a b c e i*u i) • φ i
  let D := fun e : Fin 4 => fun j => d j e • f e
  let V := fun e : Fin 4 => ∑ j ∈ t, v j*|d j e|
  let R := fun e : Fin 4 => column φ M (s \ p) + (column φ M p-D e)
  have estimate (j) (hj : j ∈ t) :
      ∑ e : Fin 4, (root (v j)*root ‖R e j‖+B*(v j*|d j e|)) ≤ root (v j)*Q j := by
    have ht := mul_le_mul_of_nonneg_left (hd j hj) (root_nn (hv j))
    rw [mul_sum] at ht
    refine le_trans (sum_le_sum fun e _ => ?_) ht
    rw [mul_add,← mul_assoc _ (P j),hfee j hj,mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left (root_mono (norm_nonneg _) ?_)
      (root_nn (hv j))) le_rfl
    have hr : (column φ M p-D e) j =
        column φ (fun i l => M i l-d l e*(direction a b c e i*u i)) p j := by
      ext x
      simp [D,f,column,mul_sum,sum_sub_distrib,sub_mul,mul_assoc]
    unfold R
    rw [Pi.add_apply]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · exact (column_norm hφ (s \ p) j).trans (sum_le_sum fun i _ => hM i j)
    rw [hr]
    exact column_norm hφ p j
  have hh' := sum_le_sum estimate
  rw [sum_comm] at hh'
  have hev : (∑ e : Fin 4, (A+B*V e + ∑ j ∈ t, root (v j)*root ‖R e j‖)) ≤
      ∑ _e : Fin 4, (A+(∑ j ∈ t, root (v j)*Q j)/4) := by
    unfold V
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,
      ← mul_sum] at hh' ⊢
    linarith only [hh']
  obtain ⟨e,_,he⟩ := exists_le_of_sum_le univ_nonempty hev
  have hf : ‖f e‖ ≤ mass u p := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_mul,direction_norm,one_mul,abs_of_nonneg (hu i)]
    exact mul_le_of_le_one_right (hu _) (hφ i)
  have hg : ‖∑ j ∈ t, d j e • z j‖ ≤ V e := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)
  have hb' : Fits (bill z t (D e)) (A+B*V e) := by
    rw [bill_shared z t (f e) (fun j => d j e)]
    exact (Fits.atom ..).mono ((root_mono (by positivity)
      (mul_le_mul hf hg (norm_nonneg _) (mass_nn hu _))).trans (hcost _ ((norm_nonneg _).trans hg)))
  have hf' := hb'.add (bill_root hv hz (R e) t)
  unfold R at hf'
  rw [bill_add,bill_sub] at hf'
  rw [block_rows hs,block,block,show bill z t (column φ M p)+bill z t (column φ M (s \ p)) =
    bill z t (D e)+(bill z t (column φ M (s \ p))+(bill z t (column φ M p)-bill z t (D e))) by abel]
  exact hf'.mono he

end CondensedApex.Roll
