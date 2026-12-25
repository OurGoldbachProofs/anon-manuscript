import Char2Symplectic.BooleanGrid
import Char2Symplectic.EvenMaxRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.PosOneInThreeSat
open Matrix
variable {m c : ℕ} {F : Type} [Field F] (φ : Formula m c)

def links (φ : Formula m c) (F : Type) [Field F] : Family (V c) (Fin 2 × V c) F :=
  fun x => blockDiagonal fun i => arrow (x i) (x (step φ i))

theorem linksGood (b : V c → Bool) :
    (links φ F (bit F ∘ b)).det ≠ 0 ↔ Consistent φ b := by
  simp [links,det_blockDiagonal,Finset.prod_ne_zero_iff,arrowTruth,Consistent]

theorem linksAff : Affine (links φ F) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases e : j = l
  · subst l
    simp only [links,blockDiagonal_apply_eq]
    fin_cases i <;> fin_cases k <;> simp [arrow] <;>
      first | exact Aff.const _ | exact Aff.proj _ | exact (Aff.const _).sub (Aff.proj _)
  · simp only [links,blockDiagonal_apply_ne _ _ _ e]
    exact Aff.const _

theorem linksSym : Sym (links φ F) := by
  intro x
  rw [links,blockDiagonal_transpose]
  congr 1
  funext j
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

theorem linksDiag : Diag (links φ F) := by
  rintro v ⟨i,j⟩ ⟨k,l⟩ h
  by_cases e : j = l
  · subst l
    fin_cases i <;> fin_cases k <;> simp_all [coeff,links,arrow]
  · simp [coeff,links,blockDiagonal_apply_ne _ _ _ e]

theorem linksThin : Thin (links φ F) 2 := by
  intro v
  refine ⟨{(0,v),(1,(step φ).symm v)},by simp,?_⟩
  rintro ⟨i,j⟩ hi u
  by_cases e : (i,j) = u
  · subst u
    fin_cases i
    · simp at hi
      simp [coeff,links,arrow,Pi.single_apply,hi]
    · simp at hi
      have hj : step φ j ≠ v := fun h => hi ((step φ).eq_symm_apply.mpr h)
      simp [coeff,links,arrow,Pi.single_apply,hj]
  exact linksDiag φ _ _ _ e

def route (φ : Formula m c) (F : Type) [Field F] : Family (V c) (V c) F :=
  fun x => Matrix.of fun i j =>
    (1 : Matrix (V c) (V c) F) i j -
    x i * ((1 : Matrix (V c) (V c) F) i j - (1 : Matrix (V c) (V c) F) (step φ i) j)

theorem routeAff : Affine (route φ F) := by
  intro i j
  simp only [route,of_apply]
  exact (Aff.const _).sub ((Aff.proj _).weight _)

theorem routeThin : Thin (route φ F) 1 := by
  intro v
  refine ⟨{v},by simp,?_⟩
  intro i hi j
  simp at hi
  simp [coeff,route,Pi.single_apply,hi]

theorem routeRow (b : V c → Bool) (i : V c) :
    route φ F (bit F ∘ b) i =
    (1 : Matrix (V c) (V c) F) (if b i then step φ i else i) := by
  by_cases e : b i = true
  · rw [ite_eq_left e]
    funext j
    simp [route,bit,e]
  · rw [ite_eq_right e]
    funext j
    simp [route,bit,e]

theorem routeGood (b : V c → Bool) :
    (route φ F (bit F ∘ b)).det ≠ 0 ↔ Consistent φ b := by
  constructor
  · intro hd i hi
    by_contra hf
    have he : i ≠ step φ i := fun e => hf (e ▸ hi)
    apply hd
    apply det_zero_of_row_eq he
    rw [routeRow,routeRow,ite_eq_left hi,ite_eq_right hf]
  · intro h
    rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
    intro u v he
    funext i
    have hp (j : V c) : u (if b j then step φ j else j) =
        v (if b j then step φ j else j) := by
      have hh := congrFun he j
      let k := if b j then step φ j else j
      simp only [mulVec,routeRow] at hh
      change ((1 : Matrix (V c) (V c) F) *ᵥ u) k = (1 *ᵥ v) k at hh
      simpa only [one_mulVec] using hh
    by_cases hi : b i = true
    · let j := (step φ).symm i
      have ej : step φ j = i := (step φ).apply_symm_apply _
      have hv : var φ i = var φ j := by simpa only [ej] using varStep φ j
      simpa only [ite_eq_left (propagate φ h hv hi),ej] using hp j
    · simpa only [ite_eq_right hi] using hp i

variable [Fintype F] [DecidableEq F]

def symmetric (φ : Formula m c) (F : Type) [Field F] [DecidableEq F] :=
  join (core c F) (links φ F)

def general (φ : Formula m c) (F : Type) [Field F] [DecidableEq F] :=
  join (core c F) (route φ F)

theorem symmetricThin : Thin (symmetric φ F) (Fintype.card F + 1) := by
  have e : Fintype.card F + 1 = Fintype.card (Extra F) + 1 + 2 := by
    have := fieldCount (F := F)
    omega
  rw [e]
  exact (banThin.joined testsThin).joined (linksThin φ)

theorem generalThin : Thin (general φ F) (Fintype.card F) := by
  have e : Fintype.card F = Fintype.card (Extra F) + 1 + 1 := (fieldCount (F := F)).symm
  rw [e]
  exact (banThin.joined testsThin).joined (routeThin φ)

theorem symmetricReduction :
    let M := symmetric φ F
    (M 0)ᵀ = M 0 ∧ Diag M ∧
    (∀ v, (coeff M v)ᵀ = coeff M v ∧ (coeff M v).rank ≤ Fintype.card F + 1) ∧
    ((∃ x : V c → F, (M 0 + ∑ v, x v • coeff M v).det ≠ 0) ↔ Satisfiable φ) := by
  have hs : Sym (symmetric φ F) := (banSym.joined testsSym).joined (linksSym φ)
  exact ⟨hs _,(banDiag.joined testsDiag).joined (linksDiag φ),fun v =>
    ⟨by simp only [coeff,transpose_sub,hs _], (symmetricThin φ).bound v⟩,
    reduction φ _ (linksAff φ) (linksGood φ)⟩

theorem generalReduction :
    let M := general φ F
    (∀ v, (coeff M v).rank ≤ Fintype.card F) ∧
    ((∃ x : V c → F, (M 0 + ∑ v, x v • coeff M v).det ≠ 0) ↔ Satisfiable φ) :=
  ⟨(generalThin φ).bound, reduction φ _ (routeAff φ) (routeGood φ)⟩

end Char2Symplectic.PosOneInThreeSat
