import QuadraticFormsAndSpinorGenera.PfisterExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Pfister

noncomputable section

universe u v
variable {K : Type u} [Field K]

open Cassels Module

/-- Regular diagonal spaces of arbitrary finite rank, including the zero space. -/
structure Space (K : Type u) [Field K] where
  ι : Type
  [finite : Fintype ι]
  a : ι → K
  nz : ∀ i, a i ≠ 0

attribute [instance] Space.finite

def Space.eval (X : Space K) (x : X.ι → K) : K := diag X.a x

def Space.join (X Y : Space K) : Space K where
  ι := X.ι ⊕ Y.ι
  a := Sum.elim X.a Y.a
  nz := Sum.rec X.nz Y.nz

def Space.minus (X : Space K) : Space K where
  ι := X.ι
  a := fun i => -X.a i
  nz := fun i => neg_ne_zero.mpr (X.nz i)

def Space.empty (K : Type u) [Field K] : Space K where
  ι := Empty
  a := Empty.elim
  nz := fun i => Empty.elim i

def Space.extend {E : Type*} [Field E] (X : Space K) (e : K →+* E) : Space E where
  ι := X.ι
  a := e ∘ X.a
  nz := fun i => (map_ne_zero e).mpr (X.nz i)

def block (X Y : Space K) :
    ((X.join Y).ι → K) ≃ₗ[K] ((X.ι → K) × (Y.ι → K)) :=
  LinearEquiv.sumArrowLequivProdArrow X.ι Y.ι K K

theorem eval_join (X Y : Space K) (v : (X.join Y).ι → K) :
    (X.join Y).eval v = X.eval (block X Y v).1 + Y.eval (block X Y v).2 := by
  change (∑ i : X.ι ⊕ Y.ι, Sum.elim X.a Y.a i * v i ^ 2) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem eval_unblock (X Y : Space K) (z : (X.ι → K) × (Y.ι → K)) :
    (X.join Y).eval ((block X Y).symm z) = X.eval z.1 + Y.eval z.2 := by
  rw [eval_join, LinearEquiv.apply_symm_apply]

theorem eval_minus (X : Space K) (x : X.minus.ι → K) : X.minus.eval x = -X.eval x := by
  change (∑ i, (-X.a i) * x i ^ 2) = -∑ i, X.a i * x i ^ 2
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem eval_empty (v : (Space.empty K).ι → K) : (Space.empty K).eval v = 0 := by
  change (∑ i : Empty, Empty.elim i * v i ^ 2) = (0 : K)
  simp

/-- Two spaces represent the same Witt class when their difference
has a totally isotropic subspace of at least half its dimension. -/
def Same (X Y : Space K) : Prop :=
  Hyperbolic (fun z : (X.ι → K) × (Y.ι → K) => X.eval z.1 - Y.eval z.2)

variable {X Y Z P : Space K}

theorem Same.join_minus : Same X Y ↔ Hyperbolic (X.join Y.minus).eval := by
  constructor
  · intro h
    refine transport (block X Y.minus).symm h ?_
    intro z hz
    rw [eval_unblock, eval_minus]
    exact (sub_eq_add_neg _ _).symm.trans hz
  · intro h
    refine transport (block X Y.minus) h ?_
    intro z hz
    rw [eval_join, eval_minus, ← sub_eq_add_neg] at hz
    exact hz

theorem Same.symm (h : Same X Y) : Same Y X := by
  refine transport (LinearEquiv.prodComm K _ _) h ?_
  intro z hz
  exact sub_eq_zero.mpr (sub_eq_zero.mp hz).symm

theorem Same.minus (h : Same X Y) : Same X.minus Y.minus := by
  refine transport (LinearEquiv.refl K _) h ?_
  intro z hz
  change X.minus.eval z.1 - Y.minus.eval z.2 = 0
  rw [eval_minus, eval_minus, sub_eq_zero.mp hz, sub_self]

theorem Same.join (h : Same X Y) (k : Same Z P) :
    Same (X.join Z) (Y.join P) := by
  let T := (LinearEquiv.prodProdProdComm K (X.ι → K) (Y.ι → K) (Z.ι → K) (P.ι → K)).trans
    ((block X Z).symm.prodCongr (block Y P).symm)
  refine transport T (orthogonal h k) ?_
  rintro ⟨⟨x,y⟩,⟨z,p⟩⟩ hz
  change X.eval x - Y.eval y + (Z.eval z - P.eval p) = 0 at hz
  change (X.join Z).eval ((block X Z).symm (x,z)) -
    (Y.join P).eval ((block Y P).symm (y,p)) = 0
  rw [eval_unblock, eval_unblock]
  dsimp only
  linear_combination hz

theorem extend_join {E : Type*} [Field E] (X Y : Space K) (e : K →+* E) :
    (X.join Y).extend e = (X.extend e).join (Y.extend e) := by
  have eq : e ∘ Sum.elim X.a Y.a = Sum.elim (e ∘ X.a) (e ∘ Y.a) := by
    funext i
    cases i <;> rfl
  simp only [Space.extend, Space.join, eq]
  rfl

theorem extend_minus {E : Type*} [Field E] (X : Space K) (e : K →+* E) :
    X.minus.extend e = (X.extend e).minus := by
  have eq : e ∘ (fun i => -X.a i) = (fun i => -e (X.a i)) := by
    funext i
    exact map_neg e _
  simp only [Space.extend, Space.minus, eq]
  rfl

variable [NeZero (2 : K)]

theorem Same.extend {E : Type*} [Field E] (h : Same X Y) (e : K →+* E) :
    Same (X.extend e) (Y.extend e) := by
  rw [Same.join_minus, ← extend_minus, ← extend_join]
  exact hyperbolic_map e _ (Same.join_minus.mp h)

theorem Same.refl (X : Space K) : Same X X := (pair_split X.a X.nz).hyperbolic

theorem Same.trans (h : Same X Y) (k : Same Y Z) : Same X Z := by
  let U := (LinearEquiv.refl K ((X.ι → K) × (Y.ι → K))).prodCongr
    (LinearEquiv.prodComm K (Y.ι → K) (Z.ι → K))
  let P := (U.trans (LinearEquiv.prodProdProdComm K _ _ _ _)).trans
    ((LinearEquiv.refl K _).prodCongr (LinearEquiv.prodComm K _ _))
  apply hyperbolic_cancel _ _ _ (pair_split Y.a Y.nz)
  refine transport P (orthogonal h k) ?_
  rintro ⟨⟨x,y⟩,⟨w,z⟩⟩ hz
  change X.eval x - Y.eval y + (Y.eval w - Z.eval z) = 0 at hz
  change X.eval x - Z.eval z + (Y.eval w - Y.eval y) = 0
  linear_combination hz

theorem Same.of_equiv (T : (X.ι → K) ≃ₗ[K] (Y.ι → K))
    (h : ∀ x, X.eval x = Y.eval (T x)) : Same X Y := by
  refine transport ((LinearEquiv.refl K _).prodCongr T) (Same.refl X) ?_
  intro z hz
  change X.eval z.1 - Y.eval (T z.2) = 0
  rwa [← h]

theorem Same.collapse (h : Same X Y) (hy : Hyperbolic Y.eval) :
    Hyperbolic X.eval := by
  apply hyperbolic_cancel _ _ _ (pair_split Y.a Y.nz)
  let P := (LinearEquiv.prodAssoc K (X.ι → K) (Y.ι → K) (Y.ι → K)).trans
    ((LinearEquiv.refl K _).prodCongr (LinearEquiv.prodComm K _ _))
  refine transport P (orthogonal h hy) ?_
  rintro ⟨⟨x,y⟩,w⟩ hz
  change X.eval x - Y.eval y + Y.eval w = 0 at hz
  change X.eval x + (Y.eval w - Y.eval y) = 0
  linear_combination hz

theorem Same.swap (X Y : Space K) : Same (X.join Y) (Y.join X) := by
  apply Same.of_equiv (((block X Y).trans (LinearEquiv.prodComm K _ _)).trans (block Y X).symm)
  intro v
  rw [eval_join, LinearEquiv.trans_apply, eval_unblock]
  exact add_comm _ _

theorem Same.assoc (X Y Z : Space K) :
    Same ((X.join Y).join Z) (X.join (Y.join Z)) := by
  let A := (block (X.join Y) Z).trans ((block X Y).prodCongr (LinearEquiv.refl K _))
  let B := ((LinearEquiv.refl K (X.ι → K)).prodCongr (block Y Z).symm).trans
    (block X (Y.join Z)).symm
  apply Same.of_equiv ((A.trans (LinearEquiv.prodAssoc K _ _ _)).trans B)
  intro v
  let s := block (X.join Y) Z v
  let t := block X Y s.1
  change ((X.join Y).join Z).eval v =
    (X.join (Y.join Z)).eval ((block X (Y.join Z)).symm (t.1,(block Y Z).symm (t.2,s.2)))
  rw [eval_join, eval_join, eval_unblock]
  dsimp only
  rw [eval_unblock]
  exact add_assoc _ _ _

omit [NeZero (2 : K)] in
theorem Same.empty_iff : Same X (Space.empty K) ↔ Hyperbolic X.eval := by
  let _ : IsEmpty (Space.empty K).ι := inferInstanceAs (IsEmpty Empty)
  let T : ((X.ι → K) × ((Space.empty K).ι → K)) ≃ₗ[K] (X.ι → K) := LinearEquiv.prodUnique
  constructor
  · intro h
    refine transport T h ?_
    intro z hz
    rw [eval_empty, sub_zero] at hz
    exact hz
  · intro h
    refine transport T.symm h ?_
    intro z hz
    rw [eval_empty, sub_zero]
    exact hz

theorem Same.add_empty (X : Space K) : Same (X.join (Space.empty K)) X := by
  let _ : IsEmpty (Space.empty K).ι := inferInstanceAs (IsEmpty Empty)
  apply Same.of_equiv ((block X (Space.empty K)).trans LinearEquiv.prodUnique)
  intro x
  rw [eval_join, eval_empty, add_zero]
  rfl

instance sameSetoid (K : Type u) [Field K] [NeZero (2 : K)] : Setoid (Space K) where
  r := Same
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩

/-- Witt group of regular diagonal spaces modulo hyperbolic differences. -/
def Witt (K : Type u) [Field K] [NeZero (2 : K)] := Quotient (sameSetoid K)

def cls (X : Space K) : Witt K := Quotient.mk (sameSetoid K) X

theorem class_eq : cls X = cls Y ↔ Same X Y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := sameSetoid K) (a := X) (b := Y) h⟩

instance wittZero : Zero (Witt K) := ⟨cls (Space.empty K)⟩

instance wittAdd : Add (Witt K) :=
  ⟨Quotient.lift₂ (fun X Y => cls (X.join Y))
    (fun _ _ _ _ h k => class_eq.mpr (Same.join h k))⟩

instance wittNeg : Neg (Witt K) :=
  ⟨Quotient.lift (fun X => cls X.minus)
    (fun _ _ h => class_eq.mpr (Same.minus h))⟩

theorem class_zero : cls X = 0 ↔ Hyperbolic X.eval := class_eq.trans Same.empty_iff

theorem class_join (X Y : Space K) : cls (X.join Y) = cls X + cls Y := rfl

theorem class_minus (X : Space K) : cls X.minus = -cls X := rfl

theorem repr_exists (w : Witt K) : ∃ X : Space K, cls X = w := Quotient.exists_rep w

instance wittGroup : AddCommGroup (Witt K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    intro x y z
    obtain ⟨X,rfl⟩ := repr_exists x
    obtain ⟨Y,rfl⟩ := repr_exists y
    obtain ⟨Z,rfl⟩ := repr_exists z
    exact class_eq.mpr (Same.assoc X Y Z)
  add_comm := by
    intro x y
    obtain ⟨X,rfl⟩ := repr_exists x
    obtain ⟨Y,rfl⟩ := repr_exists y
    exact class_eq.mpr (Same.swap X Y)
  zero_add := by
    intro x
    obtain ⟨X,rfl⟩ := repr_exists x
    exact class_eq.mpr ((Same.swap _ _).trans (Same.add_empty X))
  add_zero := by
    intro x
    obtain ⟨X,rfl⟩ := repr_exists x
    exact class_eq.mpr (Same.add_empty X)
  neg_add_cancel := by
    intro x
    obtain ⟨X,rfl⟩ := repr_exists x
    exact (class_eq.mpr (Same.swap X.minus X)).trans
      (class_zero.mpr (Same.join_minus.mp (Same.refl X)))

/-- Functoriality is obtained from extension of totally isotropic frames. -/
def scalarExtension {E : Type*} [Field E] [NeZero (2 : E)] (e : K →+* E) :
    Witt K →+ Witt E where
  toFun := Quotient.lift (fun X => cls (X.extend e))
    (fun _ _ h => class_eq.mpr (Same.extend h e))
  map_zero' := by
    change cls ((Space.empty K).extend e) = cls (Space.empty E)
    have hh : e ∘ (Empty.elim : Empty → K) = (Empty.elim : Empty → E) :=
      funext fun i => Empty.elim i
    simp only [Space.empty, Space.extend, hh]
  map_add' := by
    intro x y
    obtain ⟨X,rfl⟩ := repr_exists x
    obtain ⟨Y,rfl⟩ := repr_exists y
    change cls ((X.join Y).extend e) = cls ((X.extend e).join (Y.extend e))
    rw [extend_join]

theorem scalar_class {E : Type*} [Field E] [NeZero (2 : E)] (e : K →+* E)
    (X : Space K) : scalarExtension e (cls X) = cls (X.extend e) := rfl

end
end Pfister
end QuadraticFormsAndSpinorGenera
