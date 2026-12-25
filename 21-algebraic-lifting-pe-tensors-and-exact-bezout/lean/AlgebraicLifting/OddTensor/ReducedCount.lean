import AlgebraicLifting.OddTensor.ReducedColumns

noncomputable section
namespace AlgebraicLifting.OddTensor
open Matrix MvPolynomial Submodule
variable {A K S : Type} [Field K] [Fintype A] [Fintype S]
    {D d p r : ℕ} [CharP K p]

theorem restrictedBasis {T : (Fin (d+1) → A) → K} (h : SlotSymmetry T)
    (s : Finset A) (hs : RowBasis (flat T) s) :
    let C : (Fin d → ↥s) → Fin d → A := fun b => Subtype.val ∘ b
    RowBasis ((flat T).submatrix id C) s := by
  intro C
  have he := tailSpan h s hs
  constructor
  · rw [rank_eq_finrank_span_cols]
    change Module.finrank K (span K (Set.range ((flat T).col ∘ C))) = _
    rw [he,← rank_eq_finrank_span_cols,hs.1]
  let L : ((Fin d → A) → K) →ₗ[K] ((Fin d → ↥s) → K) :=
    { toFun := fun f => f ∘ C
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have eq := congrArg (Submodule.map L) hs.2
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at eq
  exact eq

variable [DecidableEq A]

theorem reducedExactRank (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hD : ∀ a, (T a).totalDegree ≤ D) (hd : p ∣ d+1)
    (V : Finset K) (t : S → A → K) (ht : Function.Injective t) (hv : ∀ a i, t a i ∈ V)
    (hsym : ∀ a, SlotSymmetry (eval (t a) ∘ T))
    (hl : ∀ a, DiagLaw (flat (eval (t a) ∘ T)) (t a) (d+1))
    (hr : ∀ a, (flat (eval (t a) ∘ T)).rank = r) :
    Fintype.card S ≤ cost (Fintype.card A) (r ^ d) V.card (d+1) D r := by
  classical
  let L := (Finset.univ : Finset A).powersetCard r
  have witness (a : S) : ∃ s : ↥L, RowBasis (flat (eval (t a) ∘ T)) s.val := by
    obtain ⟨s,h⟩ := chooseRows (flat (eval (t a) ∘ T))
    exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.1.symm.trans (hr a)⟩⟩, h⟩
  choose s hs using witness
  unfold cost
  rw [show (Fintype.card A).choose r = Fintype.card ↥L by simp [L]]
  apply countBy s
  intro u
  have hu : u.val.card = r := (Finset.mem_powersetCard.mp u.property).2
  let J := {a // s a = u}
  let C : (Fin d → ↥u.val) → Fin d → A := fun b => Subtype.val ∘ b
  let M := Matrix.of fun (i : A) (b : Fin d → ↥u.val) => T (Fin.cons i (C b))
  let F (a : J) := flat (eval (t a.val) ∘ T)
  have hrow (a : J) : RowBasis (F a) u.val := by
    rw [← a.property]; exact hs _
  choose c hn he using fun a : J => minorOnRows _ u.val
    (restrictedBasis (hsym _) _ (hrow a))
  have law (a : J) : DiagLaw (atPoint M (t a.val)) (t a.val) (d+1) := by
    intro y hy
    apply hl
    intro b
    have hm : (F a).col b ∈ span K (Set.range ((F a).col ∘ C)) := by
      rw [tailSpan (hsym _) _ (hrow a)]
      exact subset_span (Set.mem_range_self _)
    refine Submodule.span_induction (p := fun v _ => y ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨k,rfl⟩; exact hy k
    · exact dotProduct_zero _
    · intro x z _ _ hx hz; rw [dotProduct_add, hx, hz, add_zero]
    · intro k z _ hz; rw [dotProduct_smul, hz, smul_zero]
  have h := rowBound M (fun i b => hD (Fin.cons i (C b))) hd (Nat.succ_pos _)
    u.val c V (t ∘ Subtype.val) (ht.comp Subtype.val_injective) (fun a => hv _) law hn he
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hu] using h

theorem reducedStrata (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hD : ∀ a, (T a).totalDegree ≤ D) (hd : p ∣ d+1)
    (V : Finset K) (t : S → A → K) (ht : Function.Injective t) (hv : ∀ a i, t a i ∈ V)
    (hsym : ∀ a, SlotSymmetry (eval (t a) ∘ T))
    (hl : ∀ a, DiagLaw (flat (eval (t a) ∘ T)) (t a) (d+1))
    (hr : ∀ a, (flat (eval (t a) ∘ T)).rank ≤ r) :
    Fintype.card S ≤ ∑ i : Fin (r+1), cost (Fintype.card A) (i.val ^ d) V.card (d+1) D i := by
  let f : S → Fin (r+1) := fun a => ⟨_,Nat.lt_succ_of_le (hr a)⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  exact Finset.sum_le_sum fun i _ => reducedExactRank T hD hd V (t ∘ Subtype.val)
    (ht.comp Subtype.val_injective) (fun a => hv _) (fun a => hsym _) (fun a => hl _)
    (fun a => congrArg Fin.val a.property)

end AlgebraicLifting.OddTensor
