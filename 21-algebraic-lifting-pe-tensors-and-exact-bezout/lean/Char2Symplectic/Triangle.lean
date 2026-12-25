import Char2Symplectic.Reductions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.PosOneInThreeSat
open Matrix
variable {m c : ℕ} {F : Type} [Field F]

def triangle (x y z : F) : Matrix (Fin 3) (Fin 3) F := !![x,1,1;1,y,1;1,1,z]

def triples (c : ℕ) (F : Type) [Field F] : Family (V c) (V c) F :=
  fun x => blockDiagonal fun j => triangle (x (0,j)) (x (1,j)) (x (2,j))

theorem triplesAff : Affine (triples c F) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases e : j = l
  · subst l
    simp only [triples,blockDiagonal_apply_eq]
    fin_cases i <;> fin_cases k <;> simp [triangle] <;>
      first | exact Aff.const _ | exact Aff.proj _
  · simp only [triples,blockDiagonal_apply_ne _ _ _ e]
    exact Aff.const _

theorem triplesSym : Sym (triples c F) := by
  intro x
  rw [triples,blockDiagonal_transpose]
  congr 1
  funext j
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

theorem triplesDiag : Diag (triples c F) := by
  rintro v ⟨i,j⟩ ⟨k,l⟩ h
  by_cases e : j = l
  · subst l
    fin_cases i <;> fin_cases k <;> simp_all [coeff,triples,triangle]
  · simp [coeff,triples,blockDiagonal_apply_ne _ _ _ e]

theorem triplesThin : Thin (triples c F) 1 := by
  intro v
  refine ⟨{v},by simp,?_⟩
  rintro ⟨i,j⟩ hi u
  by_cases e : (i,j) = u
  · subst u
    simp at hi
    fin_cases i <;> simp_all [coeff,triples,triangle,Pi.single_apply]
  exact triplesDiag _ _ _ e

variable [CharP F 2]

theorem triangleTruth (a b d : Bool) :
    (triangle (bit F a) (bit F b) (bit F d)).det ≠ 0 ↔ One a b d := by
  cases a <;> cases b <;> cases d <;>
    simp [triangle,bit,One,det_fin_three,CharTwo.sub_eq_add,CharTwo.add_self_eq_zero]

theorem triplesGood (b : V c → Bool) :
    (triples c F (bit F ∘ b)).det ≠ 0 ↔ Valid b := by
  simp [triples,det_blockDiagonal,Finset.prod_ne_zero_iff,triangleTruth,Valid]

def compact (φ : Formula m c) (F : Type) [Field F] [DecidableEq F] :=
  join (join (ban c F) (triples c F)) (links φ F)

theorem evenReduction [Fintype F] [DecidableEq F] (φ : Formula m c) :
    let M := compact φ F
    (M 0)ᵀ = M 0 ∧ Diag M ∧
    (∀ v, (coeff M v)ᵀ = coeff M v ∧ (coeff M v).rank ≤ Fintype.card F + 1) ∧
    ((∃ x : V c → F, (M 0 + ∑ v, x v • coeff M v).det ≠ 0) ↔ Satisfiable φ) := by
  have hs : Sym (compact φ F) := (banSym.joined triplesSym).joined (linksSym φ)
  have ht : Thin (compact φ F) (Fintype.card F + 1) := by
    rw [show Fintype.card F + 1 = Fintype.card (Extra F) + 1 + 2 by
      have := fieldCount (F := F)
      omega]
    exact (banThin.joined triplesThin).joined (linksThin φ)
  refine ⟨hs _,(banDiag.joined triplesDiag).joined (linksDiag φ),fun v =>
    ⟨by simp only [coeff,transpose_sub,hs _], ht.bound v⟩,?_⟩
  simp only [compact,expand ((banAff.joined triplesAff).joined (linksAff φ)),joinGood,banGood]
  rw [← occurrences]
  constructor
  · rintro ⟨_,⟨⟨b,rfl⟩,h⟩,g⟩
    exact ⟨b,(triplesGood b).mp h,(linksGood φ b).mp g⟩
  · rintro ⟨b,h,g⟩
    exact ⟨_,⟨⟨b,rfl⟩,(triplesGood b).mpr h⟩,(linksGood φ b).mpr g⟩

end Char2Symplectic.PosOneInThreeSat
