module
public import InterlacingAndEntropy.EntropyConditional

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

variable {Ω α β I J : Type} [Fintype Ω] (P : Law Ω)

def proj (s : Finset I) (X : Ω → I → α) (w : Ω) : s → α := fun i => X w i

omit [Fintype Ω] in
theorem same_proj (s : Finset I) (X : Ω → I → α) (i j : Ω) :
    proj s X i = proj s X j ↔ ∀ t ∈ s, X i t = X j t := by
  simp [funext_iff, proj]

theorem H_full [Fintype I] (X : Ω → I → α) :
    H P (proj univ X) = H P X :=
  H_congr P _ X (by simp [proj, funext_iff])

theorem chain_sum (X : Ω → I → α) (Z : Ω → β)
    {R : Type} [LinearOrder R] (r : I → R) (hr : Function.Injective r) (s : Finset I) :
    H P (pair Z (proj s X)) =
    H P Z + ∑ i ∈ s, cond P (fun w => X w i) (pair Z (proj (s.filter fun j => r j < r i) X)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hm⟩ := exists_max_image s r hs
      have hpair := H_congr P (pair Z (proj s X))
        (pair (pair Z (proj (s.erase a) X)) (fun w => X w a)) (by
          intro i j
          simp only [pair, Prod.mk.injEq, same_proj, mem_erase]
          constructor
          · rintro ⟨h, h'⟩
            exact ⟨⟨h, fun t ht => h' t ht.2⟩, h' a ha⟩
          · rintro ⟨⟨h, h'⟩, h''⟩
            exact ⟨h, fun t ht => by
              by_cases ht' : t = a
              · exact ht' ▸ h''
              · exact h' t ⟨ht', ht⟩⟩)
      have her : (s.filter fun j => r j < r a) = s.erase a := by
        ext j
        simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨fun hj => h.2.ne (congrArg r hj), h.1⟩,
          fun h => ⟨h.2, lt_of_le_of_ne (hm j h.2) (fun h' => h.1 (hr h'))⟩⟩
      rw [hpair, chain, ih _ (erase_ssubset ha), ← sum_erase_add _ _ ha, her, ← add_assoc]
      congr 2
      apply sum_congr rfl
      intro i hi
      have hf : ((s.erase a).filter fun j => r j < r i) = (s.filter fun j => r j < r i) := by
        ext j
        simp only [mem_filter, mem_erase]
        refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
        intro he
        exact h.2.not_ge (he.symm ▸ hm i (mem_erase.mp hi).2)
      rw [hf]
    · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty, add_zero]
      exact H_congr P _ Z (by simp [pair, same_proj])

theorem ordered (X : Ω → I → α)
    {R : Type} [LinearOrder R] (r : I → R) (hr : Function.Injective r) (s : Finset I) :
    H P (proj s X) =
    ∑ i ∈ s, cond P (fun w => X w i) (proj (s.filter fun j => r j < r i) X) := by
  have h := chain_sum P X (fun _ => ()) r hr s
  have hh (t : Finset I) :
      H P (pair (fun _ => ()) (proj t X)) = H P (proj t X) :=
    H_congr P _ _ (by simp [pair])
  rw [hh, H_const, zero_add] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  apply le_antisymm
  · exact conditioning P _ _ _ (fun _ _ he => congrArg Prod.snd he)
  · exact conditioning P _ _ _ (fun _ _ he => Prod.ext rfl he)

theorem cond_subadditive [Fintype I] (X : Ω → I → α) (Z : Ω → β) :
    cond P X Z ≤ ∑ i, cond P (fun w => X w i) Z := by
  let e := Fintype.equivFin I
  have h := chain_sum P X Z e e.injective univ
  rw [H_congr P _ (pair Z X) (by simp [pair, proj, funext_iff]), chain] at h
  rw [add_left_cancel h]
  exact sum_le_sum fun i _ => conditioning P _ _ Z (fun _ _ he => congrArg Prod.fst he)

theorem shearer [Fintype I] [Fintype J] (X : Ω → I → α)
    (F : J → Finset I) (k : ℕ) (hk : ∀ i, k ≤ #{j | i ∈ F j}) :
    k * H P X ≤ ∑ j, H P (proj (F j) X) := by
  let e := Fintype.equivFin I
  let c := fun i => cond P (fun w => X w i) (proj (univ.filter fun t => e t < e i) X)
  calc
    _ = ∑ i, k * c i := by
      rw [← H_full, ordered P X e e.injective, mul_sum]
    _ ≤ ∑ i, ∑ j, if i ∈ F j then c i else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) (cond_nonneg P _ _)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ordered P X e e.injective]
      refine sum_le_sum fun i _ => conditioning P _ _ _ ?_
      intro w v h
      rw [same_proj] at h ⊢
      exact fun t ht => h t (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)

theorem han [Fintype I] (X : Ω → I → α) :
    ((Fintype.card I - 1 : ℕ) : ℝ) * H P X ≤ ∑ i : I, H P (proj (univ.erase i) X) := by
  apply shearer
  intro i
  have h : (univ.filter fun j : I => i ∈ (univ : Finset I).erase j) = univ.erase i := by
    ext j
    simp [ne_comm]
  rw [h, card_erase_of_mem (mem_univ _), card_univ]

def shadow (S : Finset (I → α)) (s : Finset I) : Finset (s → α) :=
  S.image fun x i => x i

theorem shadow_support (S : Finset (I → α)) (s : Finset I) :
    support (proj s (fun w : S => w.val)) = shadow S s := by
  unfold proj
  ext x
  simp [support, shadow]

theorem box [Fintype I] [Fintype J] (S : Finset (I → α))
    (F : J → Finset I) (k : ℕ) (hk : ∀ i, k ≤ #{j | i ∈ F j}) (hk' : 0 < k) :
    #S ^ k ≤ ∏ j, #(shadow S (F j)) := by
  by_cases hs : S.Nonempty
  · have : Nonempty S := hs.to_subtype
    let X : S → I → α := fun w => w.val
    have ht : 0 < (#S : ℝ) := by exact_mod_cast card_pos.mpr hs
    have hr (j : J) : 0 < (#(shadow S (F j)) : ℝ) := by
      exact_mod_cast card_pos.mpr (hs.image _)
    have ha := shearer (uniform S) X F k hk
    rw [H_uniform (X := X) Subtype.val_injective, Fintype.card_coe] at ha
    have hb : (#S : ℝ) ^ k ≤ ∏ j, (#(shadow S (F j)) : ℝ) := by
      rw [← log_le_log_iff (pow_pos ht _) (prod_pos fun j _ => hr j), log_pow,
        log_prod (fun j _ => (hr j).ne')]
      apply ha.trans
      apply sum_le_sum
      intro j _
      rw [← shadow_support]
      exact (maximum _ _).1
    exact_mod_cast hb
  · simp [not_nonempty_iff_eq_empty.mp hs, zero_pow hk'.ne']

end InterlacingAndEntropy.Entropy
