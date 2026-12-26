import CondensedFrontier.PriceBox
import CondensedFrontier.PriceAveragePack

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

variable {W : ℝ} {b : J → Bool}

lemma pack_plain (hφ : ∀ i, ‖φ i‖ ≤ 1) (hM : ∀ i j, |M i j| ≤ u i)
    (s : Finset I) (t : Finset J) :
    RandomPack z t (block φ M z s t) 0 (fun _ => mass u s) := by
  refine ⟨Unit,{()},fun _ => column φ M s,fun _ => 0,by simp,?_,by simp,?_⟩
  · intro i _
    rw [block,sub_self]
    exact Fits.zero
  intro j _
  simpa [mass] using ((column_norm (C := M) hφ s j).trans (sum_le_sum fun i _ => hM i j))

variable [DecidableEq I]

lemma pack_seven (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hM : ∀ i j, |M i j| ≤ u i) (hs : s.card = 7)
    (hw : ∑ j ∈ t, v j * active (b j) ≤ W) :
    RandomPack z t (block φ M z s t) (root (mass u s*W))
      (fun j => (1-gain (b j))*mass u s) := by
  have hvote (j : J) : Ready u s (b j) (fun i => M i j) :=
    ready_box _ hs hu (fun i _ => hM i j)
  unfold Ready at hvote
  choose d hd he using hvote
  let f := fun e : Finset I => ∑ i ∈ s, (spin e i*u i) • φ i
  let D := fun e : Finset I => fun j => d j e • f e
  let V := fun e : Finset I => ∑ j ∈ t, v j * |d j e|
  have hv' (e) : 0 ≤ V e := sum_nonneg (fun j _ => mul_nonneg (hv j) (abs_nonneg _))
  refine ⟨Finset I,s.powerset,fun e => column φ M s-D e,fun e => root (mass u s*V e),
    powerset_nonempty s,?_,?_,?_⟩
  · intro e _
    have hf : ‖f e‖ ≤ mass u s := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_mul,spin_abs,one_mul,abs_of_nonneg (hu i)]
      exact mul_le_of_le_one_right (hu _) (hφ i)
    have hg : ‖∑ j ∈ t, d j e • z j‖ ≤ V e := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)
    rw [block,bill_sub,sub_sub_cancel,bill_shared z t (f e) (fun j => d j e)]
    exact (Fits.atom ..).mono (root_mono (by positivity)
      (mul_le_mul hf hg (norm_nonneg _) (mass_nn hu _)))
  · apply avg_root (powerset_nonempty s) (fun e _ => mul_nonneg (mass_nn hu _) (hv' e))
    rw [← mul_sum,mul_left_comm (s.powerset.card:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (mass_nn hu _)
    unfold V
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [← mul_sum,mul_left_comm (s.powerset.card:ℝ)]
      exact mul_le_mul_of_nonneg_left (hd j) (hv j)
  intro j _
  refine le_trans ?_ (he j)
  refine sum_le_sum fun e _ => ?_
  have hr : (column φ M s - D e) j =
      column φ (fun i l => M i l-d l e*(spin e i*u i)) s j := by
    ext x
    simp [D,f,column,mul_sum,sum_sub_distrib,sub_mul,mul_assoc]
  dsimp only
  rw [hr]
  exact column_norm hφ s j

lemma pack_blocks (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hM : ∀ i j, |M i j| ≤ u i) (k : ℕ) (hp : p.card = 7*k)
    (hw₀ : 0 ≤ W) (hw : ∑ j ∈ t, v j * active (b j) ≤ W) :
    RandomPack z t (block φ M z p t) (root ((k:ℝ)^2*(mass u p*W)))
      (fun j => (1-gain (b j))*mass u p) := by
  induction k generalizing p with
  | zero =>
    have he : p = ∅ := card_eq_zero.mp (by simpa using hp)
    simpa [he,mass,root_zero] using (pack_plain (z := z) hφ hM p t)
  | succ k ih =>
    obtain ⟨r,hr,hc⟩ := exists_subset_card_eq (show 7 ≤ p.card by omega)
    have he : (p \ r).card = 7*k := by rw [card_sdiff_of_subset hr,hc,hp]; omega
    have hm : mass u (p \ r)+mass u r = mass u p := sum_sdiff hr
    rw [block_rows hr]
    refine (pack_seven hu hv hφ hz hM hc hw).combine (ih he) ?_ ?_
    · have hn := merge_roots (mul_nonneg (mass_nn hu r) hw₀)
        (mul_nonneg (mass_nn hu (p \ r)) hw₀) (Nat.cast_nonneg k)
      rw [← add_mul,add_comm (mass u r),hm] at hn
      exact_mod_cast hn
    intro j _
    rw [← mul_add,add_comm (mass u r),hm]

lemma pack_all (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hM : ∀ i j, |M i j| ≤ u i) (k : ℕ) (hp : p.card = 7*k) (hs : p ⊆ s)
    (hw₀ : 0 ≤ W) (hw : ∑ j ∈ t, v j * active (b j) ≤ W) :
    Fits (block φ M z s t) (root ((k:ℝ)^2*(mass u p*W)) +
      ∑ j ∈ t, root (v j)*root (mass u s-gain (b j)*mass u p)) := by
  have h := pack_blocks hu hv hφ hz hM k hp hw₀ hw
  rw [block_rows hs]
  have hm : mass u (s \ p)+mass u p = mass u s := sum_sdiff hs
  refine RandomPack.pay hv hz (h.combine (pack_plain hφ hM (s \ p) t) (add_zero _).le ?_)
  intro j _
  linarith only [hm]

end CondensedFrontier.Price
