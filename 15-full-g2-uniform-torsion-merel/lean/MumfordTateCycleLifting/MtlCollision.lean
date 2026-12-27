module

public import MumfordTateCycleLifting.MtlCube

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

namespace Cube

/-- For involutive p these are exactly the coefficient equations
for T M = M T at row p(i), column j. -/
def Comm (A : Set Op) (M : Two) : Prop :=
  ∀ T ∈ A, ∀ i j, T.c i * M i j = T.c j * M (T.p i) (T.p j)

theorem scalar {M : Two} (h : Comm small M) :
    ∃ a : ℚ, ∀ i j, M i j = if i = j then a else 0 := by
  have equal : ∀ i j, M i j ≠ 0 → i = j := by
    intro i j hn
    have step : ∀ a b, sign a * M i j = sign b * M i j → a = b := by
      intro a b he
      have hs := mul_right_cancel₀ hn he
      cases a <;> cases b <;> first | rfl | norm_num [sign] at hs
    exact Prod.ext (step i.1 j.1 (h (X false) ⟨false,.inl rfl⟩ i j))
      (Prod.ext (step i.2.1 j.2.1 (h (Y false) ⟨false,.inr (.inl rfl)⟩ i j))
        (step i.2.2 j.2.2 (h (Z false) ⟨false,.inr (.inr rfl)⟩ i j)))
  have step : ∀ T ∈ small, (∀ i, T.c i ≠ 0) → ∀ i, M (T.p i) (T.p i) = M i i :=
    fun T ht hn i => (mul_left_cancel₀ (hn i) (h T ht i i)).symm
  have he := connected (fun i => M i i)
    (step (X true) ⟨true,.inl rfl⟩ fun _ => sign_nonzero _)
    (step (Y true) ⟨true,.inr (.inl rfl)⟩ fun _ => sign_nonzero _)
    (step (Z true) ⟨true,.inr (.inr rfl)⟩ fun _ => sign_nonzero _)
  refine ⟨M (false,false,false) (false,false,false), fun i j => ?_⟩
  split
  · subst j
    exact he i
  · exact by_contra fun hn => ‹i ≠ j› (equal i j hn)

theorem same_commutant (M : Two) : Comm small M ↔ Comm large M := by
  refine ⟨fun h => ?_, fun h T ht => h T (contained ht)⟩
  obtain ⟨a, ha⟩ := scalar h
  intro T ht i j
  simp only [ha, ht.1.injective.eq_iff]
  split
  · subst i
    rfl
  · simp

theorem dim_two : Module.finrank ℚ (forms small) = 1 := by
  have hn : J ≠ 0 := by
    intro h
    have he := pairing (false,false,false)
    rw [h] at he
    exact parity_nonzero _ he.symm
  have h : forms small = Submodule.span ℚ {J} := by
    refine le_antisymm (fun f hf => Submodule.mem_span_singleton.mpr ?_) ?_
    · obtain ⟨t, he⟩ := unique_form hf
      exact ⟨t, he.symm⟩
    · rw [forms_equal]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr j_large)
  rw [h]
  exact finrank_span_singleton hn

def quartics (A : Set Op) : Submodule ℚ Four where
  carrier := {f | ∀ T ∈ A, ∀ i j k l,
    T.c i * f (T.p i) j k l + T.c j * f i (T.p j) k l +
    T.c k * f i j (T.p k) l + T.c l * f i j k (T.p l) = 0}
  zero_mem' := by intro T _ i j k l; simp
  add_mem' := by
    intro f g hf hg T ht i j k l
    simp only [Pi.add_apply]
    linear_combination hf T ht i j k l + hg T ht i j k l
  smul_mem' := by
    intro a f hf T ht i j k l
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hf T ht i j k l

def cross (i j k l : Vertex) : ℚ :=
  (eps i.1 j.1 * eps k.1 l.1) * (eps i.2.1 k.2.1 * eps j.2.1 l.2.1) *
    (eps i.2.2 l.2.2 * eps j.2.2 k.2.2)

theorem cross_in : cross ∈ quartics small := by
  rintro T ⟨b, rfl | rfl | rfl⟩ i j k l
  · simp only [X, cross]
    linear_combination
      (eps i.2.1 k.2.1 * eps j.2.1 l.2.1 * eps i.2.2 l.2.2 * eps j.2.2 k.2.2) *
      (eps k.1 l.1 * eps_move b i.1 j.1 + eps i.1 j.1 * eps_move b k.1 l.1)
  · simp only [Y, cross]
    linear_combination
      (eps i.1 j.1 * eps k.1 l.1 * eps i.2.2 l.2.2 * eps j.2.2 k.2.2) *
      (eps j.2.1 l.2.1 * eps_move b i.2.1 k.2.1 + eps i.2.1 k.2.1 * eps_move b j.2.1 l.2.1)
  · simp only [Z, cross]
    linear_combination
      (eps i.1 j.1 * eps k.1 l.1 * eps i.2.1 k.2.1 * eps j.2.1 l.2.1) *
      (eps j.2.2 k.2.2 * eps_move b i.2.2 l.2.2 + eps i.2.2 l.2.2 * eps_move b j.2.2 k.2.2)

def extra : Op := ⟨id, parity⟩

theorem extra_in : extra ∈ large := by
  refine ⟨fun _ => rfl, ?_⟩
  intro x y
  change parity x * J x y + parity y * J x y = 0
  by_cases h : J x y = 0
  · simp [h]
  · rw [on_bar (f := J) (fun T ht => j_large T (contained ht)) h]
    simp only [parity, bar, opposite]
    ring

theorem cross_out : cross ∉ quartics large := by
  intro h
  have he := h extra extra_in (false,false,false) (true,true,false)
    (false,true,true) (true,false,true)
  norm_num [extra, cross, eps, parity, sign] at he

theorem proper : small ⊂ large :=
  ⟨contained, fun h => cross_out (fun T ht => cross_in T (h ht))⟩

theorem strict_quartics : quartics large < quartics small := by
  refine lt_of_le_not_ge (fun _ h T ht => h T (contained ht)) ?_
  exact fun h => cross_out (h cross_in)

theorem collision :
    (∀ M, Comm small M ↔ Comm large M) ∧
    forms small = forms large ∧ Module.finrank ℚ (forms large) = 1 ∧
    Module.finrank ℚ (quartics large) < Module.finrank ℚ (quartics small) :=
  ⟨same_commutant, forms_equal, forms_equal ▸ dim_two,
    Submodule.finrank_lt_finrank_of_lt strict_quartics⟩

end Cube

end MumfordTateCycleLifting
