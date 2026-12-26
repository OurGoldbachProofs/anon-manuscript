import AlgebraicLifting.Resultants.MacaulayCriterion

/-! Three complementary minors of the relation matrix. Each omits one coefficient block. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix Finset

variable {d : Fin 3 → ℕ} {R : Type*} [CommRing R]

def shift {D a b c : ℕ} (i : Fin 3) (h : a+b = c) (s : Layer D c) : Layer D b :=
  ⟨Finsupp.single i a + s.val, by
    rw [mem_layers,map_add,Finsupp.degree_single]
    have := layer_degree s
    omega⟩

/-- Put the power with index k last, keeping the other indices in increasing order. -/
def marker (k : Fin 3) : Relations d → Cols d
  | .inl s => if k = 0 then .inl (shift 1 (add_comm _ _) s)
    else .inr (.inl (shift 0 rfl s))
  | .inr (.inl s) => if k = 0 then .inl (shift 2 (add_comm _ _) s)
    else .inr (.inr (shift 0 rfl s))
  | .inr (.inr s) => if k = 1 then .inr (.inl (shift 2 (add_comm _ _) s))
    else .inr (.inr (shift 1 rfl s))

def orientation (k : Fin 3) : Relations d → R
  | .inl _ => if k = 0 then -1 else 1
  | .inr (.inl _) => if k = 0 then -1 else 1
  | .inr (.inr _) => if k = 1 then -1 else 1

def extractor (d : Fin 3 → ℕ) (k : Fin 3) : Matrix (Relations d) (Cols d) R :=
  Matrix.of fun s t => if marker k s = t then orientation k s else 0

theorem extractor_mul {n : Type} (k : Fin 3) (A : Matrix (Cols d) n R) (s : Relations d) (t : n) :
    (extractor (R := R) d k * A) s t = orientation (R := R) k s * A (marker k s) t := by
  rw [Matrix.mul_apply]
  simp [extractor]

def correction (d : Fin 3 → ℕ) (k : Fin 3) (f : Fin 3 → Form R) : Matrix (Relations d) (Relations d) R :=
  extractor (R := R) d k * koszul d f

theorem correction_apply (k : Fin 3) (f : Fin 3 → Form R) (s t : Relations d) :
    correction d k f s t = orientation (R := R) k s * koszul d f (marker k s) t :=
  extractor_mul k _ _ _

theorem shift_ne {a b c D a' : ℕ} {i j : Fin 3} (hij : i ≠ j)
    (ha : D < a+c) (s : Layer D b) (t : Layer D c) :
    Finsupp.single i a + s.val ≠ Finsupp.single j a' + t.val := by
  intro he
  have hv := DFunLike.congr_fun he i
  rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hij] at hv
  have := layer_degree t
  have := Finsupp.le_degree i t.val
  omega

def powers (d : Fin 3 → ℕ) (i : Fin 3) : Form R := X i ^ d i

set_option maxHeartbeats 1200000 in
theorem correction_powers (hd : ∀ i, 0 < d i) (k : Fin 3) :
    correction d k (powers d : Fin 3 → Form R) = 1 := by
  have h := hd 0
  have e₀ : critical d < d 0 + (d 1 + d 2) := by unfold critical; omega
  have e₁ : critical d < d 1 + (d 0 + d 2) := by unfold critical; omega
  have e₂ : critical d < d 2 + (d 0 + d 1) := by unfold critical; omega
  apply Matrix.ext
  intro s t
  rw [correction_apply,Matrix.one_apply]
  fin_cases k <;> rcases s with s|(s|s) <;> rcases t with t|(t|t) <;>
    simp [marker,orientation,koszul,multBlock,powers,X_pow_eq_monomial,
      monomial_mul_monomial,coeff_monomial,shift,eq_comm] <;>
    first | split_ifs <;> simp | intro he; exfalso; refine shift_ne ?_ ?_ _ _ he <;>
      first | decide | assumption

theorem place_zero (s : Layer (critical d) (d 0)) : place d 0 s = .inl s := rfl
theorem place_one (s : Layer (critical d) (d 1)) : place d 1 s = .inr (.inl s) := rfl
theorem place_two (s : Layer (critical d) (d 2)) : place d 2 s = .inr (.inr s) := rfl

theorem marker_ne_pivot (s : Relations d) (t : Rows d) : marker 2 s ≠ pivot t := by
  generalize ht : tag t = i
  have h := tag_le t
  rw [ht] at h
  have he : pivot t = place d i (removePower t i h) := by
    subst i
    rfl
  rw [he]
  have ht' : i = 0 ∨ (t.val 0 < d 0 ∧ (i = 1 ∨ t.val 1 < d 1)) := by
    unfold tag at ht
    split_ifs at ht <;> omega
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;> rcases s with s|(s|s) <;>
    simp [marker,place_zero,place_one,place_two,shift,removePower] <;> intro e
  all_goals
    first
    | have hv := DFunLike.congr_fun e 0
      simp at hv
      simp at ht'
      omega
    | have hv := DFunLike.congr_fun e 1
      simp at hv
      simp at ht'
      omega

theorem extractor_pivot (d : Fin 3 → ℕ) :
    extractor (R := R) d 2 * selector (R := R) (pivot (d := d)) = 0 := by
  apply Matrix.ext
  intro s t
  rw [extractor_mul]
  simp [selector,marker_ne_pivot]

end AlgebraicLifting.Resultants
