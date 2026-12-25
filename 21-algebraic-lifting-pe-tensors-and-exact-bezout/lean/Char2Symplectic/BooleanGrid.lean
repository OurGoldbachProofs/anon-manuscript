import Char2Symplectic.Assembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.PosOneInThreeSat
open Matrix
variable {m c : ℕ} {F : Type} [Field F]

abbrev Extra (F : Type) [Field F] := {a : F // ¬(a = 0 ∨ a = 1)}

def ban (c : ℕ) (F : Type) [Field F] [DecidableEq F] : Family (V c) (Extra F × V c) F :=
  fun x => diagonal fun i => x i.2 - i.1.val

variable [DecidableEq F]

theorem banAff : Affine (ban c F) := by
  intro i j
  by_cases e : i = j
  · subst j
    simp only [ban,diagonal_apply_eq]
    exact (Aff.proj _).sub (Aff.const _)
  · simp only [ban,diagonal_apply_ne _ e]
    exact Aff.const _

theorem banSym : Sym (ban c F) := by intro x; simp [ban]

theorem banDiag : Diag (ban c F) := by
  intro v i j e
  simp [coeff,ban,diagonal_apply_ne _ e]

variable [Fintype F]

theorem fieldCount : Fintype.card (Extra F) + 2 = Fintype.card F := by
  have he : Fintype.card {a : F // a = 0 ∨ a = 1} = 2 := by
    rw [Fintype.card_subtype]
    have hs : (Finset.univ.filter fun a : F => a = 0 ∨ a = 1) = {0,1} := by ext; simp
    simp [hs]
  unfold Extra
  rw [Fintype.card_subtype_compl,he,Nat.sub_add_cancel (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)]

theorem banThin : Thin (ban c F) (Fintype.card (Extra F)) := by
  intro v
  refine ⟨Finset.univ ×ˢ {v}, by simp, ?_⟩
  rintro ⟨a,i⟩ hi j
  by_cases e : (a,i) = j
  · subst j
    simp at hi
    simp [coeff,ban,Pi.single_apply,Ne.symm hi]
  exact banDiag _ _ _ e

theorem banGood (x : V c → F) : (ban c F x).det ≠ 0 ↔ ∃ b, x = bit F ∘ b := by
  simp only [ban,det_diagonal,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left,
    sub_ne_zero,Prod.forall]
  constructor
  · intro h
    refine ⟨fun i => decide (x i = 1), ?_⟩
    funext i
    by_cases he : x i = 1
    · simp [he,bit]
    have hz : x i = 0 := by
      by_contra hn
      exact h ⟨x i, by simp [hn,he]⟩ i.1 i.2 rfl
    simp [hz,bit]
  · rintro ⟨b,rfl⟩ a i j e
    apply a.property
    cases h : b (i,j) <;> simp [Function.comp_apply,bit,h] at e <;> simp [← e]

abbrev Core (c : ℕ) (F : Type) [Field F] :=
  (Extra F × V c) ⊕ (Fin 4 × Fin c)

def core (c : ℕ) (F : Type) [Field F] [DecidableEq F] : Family (V c) (Core c F) F :=
  join (ban c F) (tests c F)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem reduction (φ : Formula m c) (N : Family (V c) I F) (ha : Affine N)
    (ht : ∀ b, (N (bit F ∘ b)).det ≠ 0 ↔ Consistent φ b) :
    (∃ x : V c → F, (join (core c F) N 0 +
      ∑ v, x v • coeff (join (core c F) N) v).det ≠ 0) ↔ Satisfiable φ := by
  simp only [expand ((banAff.joined testsAff).joined ha),core,joinGood,banGood]
  rw [← occurrences]
  constructor
  · rintro ⟨_,⟨⟨b,rfl⟩,h⟩,g⟩
    exact ⟨b,(testsGood b).mp h,(ht b).mp g⟩
  · rintro ⟨b,h,g⟩
    exact ⟨_,⟨⟨b,rfl⟩,(testsGood b).mpr h⟩,(ht b).mpr g⟩

end Char2Symplectic.PosOneInThreeSat
