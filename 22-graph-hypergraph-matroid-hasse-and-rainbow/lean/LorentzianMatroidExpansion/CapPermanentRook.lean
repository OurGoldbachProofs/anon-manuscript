module
public import LorentzianMatroidExpansion.ExponentBounds

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Capacity

open Finset
variable {I J : Type} [Fintype I]

theorem map_permute (f : I → J) (σ : Equiv.Perm I) :
    univ.val.map (f ∘ σ) = univ.val.map f := by
  have h : univ.val.map σ = (univ : Finset I).val := by
    change univ.val.map (σ.toEmbedding) = _
    rw [← map_val, map_univ_of_surjective σ.surjective]
  rw [← Multiset.map_map, h]

section
variable [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Each row chooses one column. The column may be repeated up to its quota. -/
def quotaTable (A : J → Vec I) (u : J → ℕ) : Table J :=
  boxed u (pull A distinctTable)

theorem quota_lorentzian (A : J → Vec I) (u : J → ℕ) (ha : ∀ j i, 0 ≤ A j i) :
    Lorentzian (Fintype.card I) (quotaTable A u) :=
  ((distinct_lorentzian _).change ha).box u

def legal (u : J → ℕ) (f : I → J) : Prop :=
  ∀ j, (univ.val.map f).count j ≤ u j

instance legalDecidable (u : J → ℕ) (f : I → J) : Decidable (legal u f) := by
  unfold legal
  infer_instance

def total (A : J → Vec I) (u : J → ℕ) (x : Vec J) : ℝ :=
  ∑ f : I → J, if legal u f then ∏ i, (x (f i) * A (f i) i) else 0

theorem total_permute (A : J → Vec I) (u : J → ℕ) (x : Vec J) (σ : Equiv.Perm I) :
    (∑ f : I → J, if legal u f then ∏ i, (x (f i) * A (f i) (σ i)) else 0) =
      total A u x := by
  apply Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl J))
  intro f
  change (if legal u f then _ else _) =
    if legal u (f ∘ σ.symm) then ∏ i, x (f (σ.symm i)) * A (f (σ.symm i)) i else 0
  have h : legal u (f ∘ σ.symm) ↔ legal u f := by
    unfold legal
    rw [map_permute]
  simp only [h]
  rw [← Equiv.prod_comp σ (fun i => x (f (σ.symm i)) * A (f (σ.symm i)) i)]
  simp

theorem quota_entry (A : J → Vec I) (u : J → ℕ) (f : I → J) :
    quotaTable A u (univ.val.map f) =
      if legal u f then ∑ σ : Equiv.Perm I, ∏ i, A (f i) (σ i) else 0 := by
  have he : (univ.val.map f).toList.Perm (univ.val.toList.map f) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe]
    simp
  change (if legal u f then pull A distinctTable (univ.val.map f) else 0) = _
  congr 1
  rw [pull, mix_perm _ (he.map A), List.map_map]
  exact matching_sum (A ∘ f)

theorem quota_expansion [Nonempty J] (A : J → Vec I) (u : J → ℕ) (x : Vec J) :
    diag (quotaTable A u) (Fintype.card I) x =
      ∑ f : I → J, ∑ σ : Equiv.Perm I,
        if legal u f then ∏ i, (x (f i) * A (f i) (σ i)) else 0 := by
  have h := assignment_sum (fun _ : I => x) (quotaTable A u) univ
  rw [card_univ] at h
  have hc : 0 < (Fintype.card J : ℝ)^(Fintype.card I) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have ht := mul_left_cancel₀ hc.ne' h
  rw [pull, List.map_const', Multiset.length_toList,
    show (univ : Finset I).val.card = Fintype.card I from card_univ] at ht
  rw [diag, ht]
  apply sum_congr rfl
  intro f _
  rw [summand, quota_entry]
  by_cases hf : legal u f
  · simp [hf, mul_sum, prod_mul_distrib]
  simp [hf]

theorem quota_value [Nonempty J] (A : J → Vec I) (u : J → ℕ) (x : Vec J) :
    eval (quotaTable A u) (Fintype.card I) x = total A u x := by
  rw [eval, quota_expansion, sum_comm]
  simp only [total_permute, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

end

variable [DecidableEq J]

theorem rook_legal (f : I → Option J) :
    legal (fun j => j.elim (Fintype.card I) (fun _ => 1)) f ↔
    ∀ j, (univ.val.map f).count (some j) ≤ 1 := by
  refine ⟨fun h j => h (some j), ?_⟩
  rintro h (_|j)
  · have hu := Multiset.count_le_card none (univ.val.map f)
    rw [Multiset.card_map, show (univ : Finset I).val.card = Fintype.card I from card_univ] at hu
    exact hu
  exact h j

variable [DecidableEq I] [Fintype J]

theorem rook_value (W : I → J → ℝ) (x : Vec (Option J)) :
    eval (rook W) (Fintype.card I) x =
      ∑ f : I → Option J,
        if ∀ j, (univ.val.map f).count (some j) ≤ 1 then
          ∏ i, (x (f i) * board W (f i) i) else 0 := by
  change eval (quotaTable (board W) (fun j => j.elim (Fintype.card I) (fun _ => 1)))
    (Fintype.card I) x = _
  simp only [quota_value, total, rook_legal]

/-- An assignment with distinct occupied columns contributes one factor z(true)
per rook, one factor z(false) per unmatched row, and its edge weights. -/
theorem rook_binary_value (W : I → J → ℝ) (z : Vec Bool) :
    eval (rookBinary W) (Fintype.card I) z =
      ∑ f : I → Option J,
        if ∀ j, (univ.val.map f).count (some j) ≤ 1 then
          ∏ i, ((z (f i).isSome) * (f i).elim 1 (W i)) else 0 := by
  have he : eval (rookBinary W) (Fintype.card I) z =
      eval (rook W) (Fintype.card I) (fun j => z j.isSome) := by
    have hv : imageVec (fun (b : Bool) (j : Option J) => if j.isSome = b then 1 else 0) z =
        fun j => z j.isSome := by
      funext j
      simp [imageVec, mul_ite]
    simp [eval, diag, rookBinary, mix_pull, pull, mix_nil, hv]
  rw [he, rook_value]
  rfl

end LorentzianMatroidExpansion.Capacity
