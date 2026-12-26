import TwistCompatibility.Elliptic.Boundary.EqPivot

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.Jacobian
open Matrix Submodule Module
open scoped Classical
open MvPolynomial (C X eval pderiv)
open TwistCompatibility.Upstream.Frequency

variable {K ι : Type} [Field K] [Fintype ι] {n k : ℕ}

/-- A rank lower bound selects k independent equations. -/
theorem choose_rows (T : Matrix ι (Fin n) K) (hk : k ≤ T.rank) :
    ∃ I : Fin k → ι, LinearIndependent K (T.row ∘ I) := by
  obtain ⟨s,_,_,hsp,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K T.row) (Set.empty_subset Set.univ)
  have hs : span K (Set.range (T.row ∘ (Subtype.val : ↥s → ι))) =
      span K (Set.range T.row) := by
    rw [Set.range_comp,Subtype.range_coe]
    apply le_antisymm (span_mono (Set.image_subset_range T.row s))
    apply span_le.mpr
    rwa [Set.image_univ] at hsp
  have hil : LinearIndependent K (T.row ∘ (Subtype.val : ↥s → ι)) := hli.linearIndependent_restrict
  rw [rank_eq_finrank_span_row,← hs,finrank_span_eq_card hil] at hk
  let f := (Fintype.equivFin ↥s).symm ∘ Fin.castLE hk
  exact ⟨Subtype.val ∘ f,hli.linearIndependent_restrict.comp f
    ((Fintype.equivFin ↥s).symm.injective.comp (Fin.castLE_injective hk))⟩

/-- Complete by coordinate forms. Only n-k scalar coordinates need to be fixed. -/
theorem complete (u : Fin k → Col K n) (hu : LinearIndependent K u) :
    ∃ J : Fin (n-k) → Fin n, LinearIndependent K
      (Sum.elim u (fun j => Pi.single (J j) (1 : K))) := by
  let f : Fin k ⊕ Fin n → Col K n := Sum.elim u (Pi.basisFun K (Fin n))
  have h₀ : LinearIndepOn K f (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hu
  obtain ⟨b,_,hb,hs,hli⟩ := exists_linearIndepOn_extension h₀ (Set.subset_univ _)
  let t := {j : Fin n | Sum.inr j ∈ b}
  let j : Fin k ⊕ ↥t → Fin k ⊕ Fin n := Sum.map id Subtype.val
  have he : Set.range j = b := by
    ext z
    constructor
    · rintro ⟨z|z,rfl⟩
      · exact hb (Set.mem_range_self z)
      · exact z.property
    · intro h
      cases z with
      | inl i => exact ⟨.inl i,rfl⟩
      | inr i => exact ⟨.inr ⟨i,h⟩,rfl⟩
  have hj : Function.Injective j := Sum.map_injective.mpr
    ⟨Function.injective_id,Subtype.val_injective⟩
  have hi : LinearIndependent K (f ∘ j) :=
    (linearIndepOn_range_iff hj f).mp (he.symm ▸ hli)
  have ht : span K (Set.range (f ∘ j)) = ⊤ := by
    rw [Set.range_comp,he,eq_top_iff,← (Pi.basisFun K (Fin n)).span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hs ⟨.inr i,Set.mem_univ _,rfl⟩
  have hr : Fintype.card ↥t = n-k := by
    have d := finrank_span_eq_card hi
    rw [ht,finrank_top,finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at d
    omega
  let e := (Fintype.equivFinOfCardEq hr).symm
  let g : Fin k ⊕ Fin (n-k) → Fin k ⊕ ↥t := Sum.map id e
  refine ⟨Subtype.val ∘ e,?_⟩
  have eq : Sum.elim u (fun i => Pi.single (e i).val (1 : K)) = (f ∘ j) ∘ g := by
    funext z
    rcases z with z|z
    · rfl
    · simp [f,j,g]
  rw [Function.comp_def (f := Subtype.val),eq]
  exact hi.comp g (Sum.map_injective.mpr ⟨Function.injective_id,e.injective⟩)

def split (hn : k ≤ n) : Fin n ≃ Fin k ⊕ Fin (n-k) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm

def jac (F : ι → MvPolynomial (Fin n) K) (x : Col K n) :=
  Matrix.of fun i j => eval x (pderiv j (F i))

def constraints (F : ι → MvPolynomial (Fin n) K) (hn : k ≤ n)
    (I : Fin k → ι) (J : Fin (n-k) → Fin n) (a : Col K (n-k)) :
    Fin n → MvPolynomial (Fin n) K :=
  Sum.elim (F ∘ I) (fun j => X (J j) - C (a j)) ∘ split hn

omit [Fintype ι] in
theorem full_rank (F : ι → MvPolynomial (Fin n) K) (x : Col K n) (hn : k ≤ n)
    (I : Fin k → ι) (J : Fin (n-k) → Fin n)
    (hi : LinearIndependent K (Sum.elim ((jac F x).row ∘ I) (fun j => Pi.single (J j) (1:K))))
    (a : Col K (n-k)) : (jac (constraints F hn I J a) x).det ≠ 0 := by
  have eq : (jac (constraints F hn I J a) x).row =
      Sum.elim ((jac F x).row ∘ I) (fun j => Pi.single (J j) (1:K)) ∘ split hn := by
    ext i j
    obtain ⟨z,rfl⟩ := (split hn).symm.surjective i
    cases z with
    | inl i => simp [jac,constraints]
    | inr i => simp [jac,constraints,MvPolynomial.pderiv_X,Pi.single_apply,
        apply_ite (eval x),eq_comm]
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card]
  exact LinearIndependent.rank_matrix (M := jac (constraints F hn I J a) x)
    (eq.symm ▸ hi.comp (split hn) (split hn).injective)

end TwistCompatibility.Elliptic.Boundary.EqNine.Jacobian
