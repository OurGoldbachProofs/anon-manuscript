import NumberFieldTwoTorsion.Reciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsion
open Module LinearMap

abbrev Characters (c : ℕ) := Fin c → Bit
variable {c s t : ℕ}

/-- Delete the redundant evaluation at the distinguished prime. -/
def residual (old : Characters c →ₗ[Bit] Characters s)
    (fresh : Characters c →ₗ[Bit] Characters (t+1)) :
    Characters c →ₗ[Bit] Characters s × Characters t where
  toFun x := (old x, fun i => fresh x i.succ)
  map_add' x y := by simp; rfl
  map_smul' a x := by simp; rfl

variable (old : Characters c →ₗ[Bit] Characters s)
    (fresh : Characters c →ₗ[Bit] Characters (t+1))

/-- Vanishing on the support of a principal product. -/
theorem vanish_iff (rel : ∀ x, ∑ i, fresh x i = 0) (x : Characters c) :
    x ∈ ker (residual old fresh) ↔ old x = 0 ∧ fresh x = 0 := by
  rw [mem_ker]
  change (old x, fun i : Fin t => fresh x i.succ) = ((0,0) : Characters s × Characters t) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  have hh := rel x
  rw [Fin.sum_univ_succ] at hh
  have hz (i : Fin t) : fresh x i.succ = 0 := congrFun h i
  simp only [hz, Finset.sum_const_zero, add_zero] at hh
  funext i
  refine Fin.cases hh (fun j => ?_) i
  exact congrFun h j

theorem residual_rank :
    finrank Bit (ker (residual old fresh)) + finrank Bit (range (residual old fresh)) = c ∧
    finrank Bit (range (residual old fresh)) ≤ s+t := by
  constructor
  · rw [add_comm, finrank_range_add_finrank_ker]
    simp [Characters]
  · simpa [Characters, finrank_prod, finrank_pi] using (range (residual old fresh)).finrank_le

variable {X : Type} [AddCommGroup X] [Module Bit X]
    (locNew : X →ₗ[Bit] Characters 2)
    (embed : (Characters c × Characters c) →ₗ[Bit] X)

/-- Two independent unramified coordinates give the exact rank of their contribution. -/
theorem two_copies (hi : Function.Injective embed) :
    let R := ker (residual old fresh)
    finrank Bit (range (embed.comp (R.subtype.prodMap R.subtype))) +
      2 * finrank Bit (range (residual old fresh)) = 2*c := by
  intro R
  have hj : Function.Injective (embed.comp (R.subtype.prodMap R.subtype)) := by
    intro a b h
    have h' : (a.1.val, a.2.val) = (b.1.val, b.2.val) := hi h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  rw [finrank_range_of_inj hj, finrank_prod]
  have hr := (residual_rank old fresh).1
  dsimp [R]
  omega

/-- The Selmer space S contains the unramified pairs where all evaluations
vanish. The two torsion witnesses are encoded by surjectivity at one new prime. -/
theorem class_obstruction [FiniteDimensional Bit X] (S : Submodule Bit X)
    (rel : ∀ x, ∑ i, fresh x i = 0)
    (hi : Function.Injective embed)
    (hv : ∀ p, locNew (embed p) = 0)
    (hin : ∀ x y, old x = 0 → fresh x = 0 → old y = 0 → fresh y = 0 → embed (x,y) ∈ S)
    (ht : Function.Surjective (locNew.domRestrict S)) :
    2 + 2 * (c - finrank Bit (range (residual old fresh))) ≤ finrank Bit S ∧
    2 + 2 * (c - (s+t)) ≤ finrank Bit S := by
  let R := ker (residual old fresh)
  let lift : (R × R) →ₗ[Bit] S :=
    (embed.comp (R.subtype.prodMap R.subtype)).codRestrict S (by
      rintro ⟨x,y⟩
      have hx := (vanish_iff old fresh rel _).mp x.property
      have hy := (vanish_iff old fresh rel _).mp y.property
      exact hin x y hx.1 hx.2 hy.1 hy.2)
  have hj : Function.Injective lift := by
    intro a b h
    have h' : (a.1.val, a.2.val) = (b.1.val, b.2.val) := hi (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hle : range lift ≤ ker (locNew.domRestrict S) := by
    rintro _ ⟨p,rfl⟩
    exact hv _
  have hl := Submodule.finrank_mono hle
  rw [finrank_range_of_inj hj, finrank_prod] at hl
  have hd := (locNew.domRestrict S).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr ht, finrank_top] at hd
  have h2 : finrank Bit (Characters 2) = 2 := by simp [Characters]
  rw [h2] at hd
  obtain ⟨he,hb⟩ := residual_rank old fresh
  dsimp [R] at hl
  omega

end NumberFieldTwoTorsion
