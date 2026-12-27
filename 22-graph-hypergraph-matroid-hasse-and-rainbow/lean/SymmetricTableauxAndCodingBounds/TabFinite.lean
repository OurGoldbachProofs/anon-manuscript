module
public import SymmetricTableauxAndCodingBounds.TabRSK

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

/-- A partition of n, padded by zeros. -/
abbrev Diagram (n : ℕ) := {a : Shape // Valid a ∧ size a = n}

variable {n : ℕ} {a : Shape}

lemma Diagram.tail (b : Diagram n) {i : ℕ} (hi : n ≤ i) : b.val i = 0 := by
  have hb := b.property.1
  exact hb.row_zero hb.height_zero
    (hb.height_le_size.trans (b.property.2.le.trans hi))

def Diagram.encode (b : Diagram n) (i : Fin n) : Fin (n+1) :=
  ⟨b.val i, Nat.lt_succ_of_le ((b.property.1.row_le i).trans_eq b.property.2)⟩

lemma Diagram.encode_injective (n : ℕ) : Function.Injective (@Diagram.encode n) := by
  intro b c h
  apply Subtype.ext
  funext i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
  · rw [Diagram.tail b (by omega : n ≤ i), Diagram.tail c (by omega : n ≤ i)]

noncomputable instance diagramFintype (n : ℕ) : Fintype (Diagram n) :=
  Fintype.ofInjective _ (Diagram.encode_injective n)

noncomputable def SSYT.encode (T : SSYT a n) (i : Fin n) (j : Fin (height a)) :
    Fin (size a + 1) :=
  ⟨T.step i j, Nat.lt_succ_of_le ((T.le i j).trans (T.valid_shape.row_le j))⟩

@[ext] theorem SSYT.ext {T U : SSYT a n} (h : ∀ i < n, T.step i = U.step i) : T = U := by
  have he : T.step = U.step := by
    funext i
    rcases lt_or_ge i n with hi|hi
    · exact h i hi
    · rw [T.stop i hi, U.stop i hi]
  cases T; cases U; congr

lemma SSYT.encode_injective (a : Shape) (n : ℕ) :
    Function.Injective (@SSYT.encode n a) := by
  intro T U h
  apply SSYT.ext
  intro i hi
  funext j
  by_cases hj : j < height a
  · exact congrArg Fin.val (congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩)
  · have hz := T.valid_shape.row_zero T.valid_shape.height_zero (le_of_not_gt hj)
    exact (Nat.eq_zero_of_le_zero ((T.le i j).trans_eq hz)).trans
      (Nat.eq_zero_of_le_zero ((U.le i j).trans_eq hz)).symm

noncomputable instance ssytFintype (a : Shape) (n : ℕ) : Fintype (SSYT a n) :=
  Fintype.ofInjective _ (SSYT.encode_injective a n)

/-- Standard tableaux of a fixed shape, with one cell per label. -/
abbrev SYT (a : Diagram n) := {T : SSYT a.val n // ∀ i, T.content i = 1}

noncomputable instance sytFintype (b : Diagram n) : Fintype (SYT b) := by
  classical
  unfold SYT
  infer_instance

abbrev StandardPair (n : ℕ) := Σ b : Diagram n, SYT b × SYT b

def forget (u : StandardPair n) : Pair n n := ⟨u.1.val, u.2.1.val, u.2.2.val⟩

lemma forget_injective (n : ℕ) : Function.Injective (@forget n) := by
  rintro ⟨⟨a,ha⟩,⟨p,hp⟩,⟨q,hq⟩⟩ ⟨⟨b,hb⟩,⟨x,hx⟩,⟨y,hy⟩⟩ h
  simp only [forget, Sigma.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq h)
  rfl

lemma of_content_one (T : SSYT a n) (h : ∀ i, T.content i = 1) : size a = n := by
  rw [← T.content_sum]
  simp [h]

def standardize (u : Pair n n) (hp : ∀ j, u.2.1.content j = 1)
    (hq : ∀ i, u.2.2.content i = 1) : StandardPair n :=
  ⟨⟨u.1,u.2.1.valid_shape,of_content_one _ hp⟩, ⟨u.2.1,hp⟩, ⟨u.2.2,hq⟩⟩

/-- Matrix convention. Row i has its sole one at σ i. -/
def permMatrix (σ : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  if σ i = j then 1 else 0

lemma perm_row (σ : Equiv.Perm (Fin n)) (i : Fin n) : ∑ j, permMatrix σ i j = 1 := by
  simp [permMatrix]

lemma perm_col (σ : Equiv.Perm (Fin n)) (j : Fin n) : ∑ i, permMatrix σ i j = 1 := by
  simp [permMatrix, ← Equiv.eq_symm_apply]

lemma perm_inv (σ : Equiv.Perm (Fin n)) :
    permMatrix σ⁻¹ = fun i j => permMatrix σ j i := by
  funext i j
  simp only [permMatrix, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  simp only [eq_comm]

lemma perm_inj (n : ℕ) : Function.Injective (@permMatrix n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have e := congrFun (congrFun h i) (τ i)
  simpa [permMatrix] using e

lemma sum_one_entry {f : Fin n → ℕ} (h : ∑ i, f i = 1) :
    ∃! i, f i = 1 := by
  obtain ⟨i,hi,hp⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (show 0 < ∑ j, f j by omega)
  have ht := (sum_erase_add univ f hi).trans h
  have hz : ∑ j ∈ univ.erase i, f j = 0 := by omega
  refine ⟨i, by omega, ?_⟩
  intro j hj
  by_contra hne
  have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
    (mem_erase.mpr ⟨hne,mem_univ _⟩)
  omega

def select (f : Fin n → ℕ) (h : ∑ i, f i = 1) : Fin n :=
  Fintype.choose (fun i => f i = 1) (sum_one_entry h)

lemma select_spec (f : Fin n → ℕ) (h : ∑ i, f i = 1) : f (select f h) = 1 :=
  Fintype.choose_spec (fun i => f i = 1) (sum_one_entry h)

lemma select_eq (f : Fin n → ℕ) (h : ∑ i, f i = 1) (j : Fin n) :
    (if select f h = j then 1 else 0) = f j := by
  have hj := select_spec f h
  split
  next he => exact he ▸ hj.symm
  next he =>
    have ht := sum_erase_add univ f (mem_univ (select f h))
    have hz : ∑ i ∈ univ.erase (select f h), f i = 0 := by omega
    exact ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
      (mem_erase.mpr ⟨Ne.symm he, mem_univ _⟩)).symm

def readPerm (B : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, B i j = 1) (hc : ∀ j, ∑ i, B i j = 1) : Equiv.Perm (Fin n) where
  toFun i := select (B i) (hr i)
  invFun j := select (fun i => B i j) (hc j)
  left_inv i := (sum_one_entry (hc (select (B i) (hr i)))).unique
    (select_spec _ (hc _)) (select_spec _ (hr i))
  right_inv j := (sum_one_entry (hr (select _ (hc j)))).unique
    (select_spec _ (hr _)) (select_spec _ (hc j))

theorem perm_read (B : Fin n → Fin n → ℕ) (hr hc) : permMatrix (readPerm B hr hc) = B := by
  funext i j
  exact select_eq (B i) (hr i) j

end SymmetricTableauxAndCodingBounds.Tableau
