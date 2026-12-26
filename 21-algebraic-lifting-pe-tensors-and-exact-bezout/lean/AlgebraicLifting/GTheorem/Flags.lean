import AlgebraicLifting.PolytopeEuler.Exposed

/-! The polarization restricted by a flag of distinct facets. The slots I
hold the first copy of a class, R its second copy, H the support vector
and J the fixed coordinate directions cutting out the face. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ} {B : TopFan s o}
variable {I J H R : Finset (Idx d)} {j : Idx d} {a : Word d (Index s)}
variable {T : Type} [Fintype T]
variable {p : ChamberPolar B.D} {A : T → Tuple d (Index s)} {x : T → ℝ}

structure Frame (I J H R : Finset (Idx d)) : Prop where
  ij : Disjoint I J
  ih : Disjoint I H
  jh : Disjoint J H
  rest : R = univ \ (I ∪ J ∪ H)
  card : R.card = I.card

def input (p : ChamberPolar B.D) (A : T → Tuple d (Index s))
    (I : Finset (Idx d)) (x : T → ℝ) (W : Tuple d (Index s)) :=
  ∑ t, x t * p.T (I.piecewise (A t) W)

def ZeroOn (p : ChamberPolar B.D) (A : T → Tuple d (Index s))
    (I J H : Finset (Idx d)) (a : Word d (Index s)) (x : T → ℝ) : Prop :=
  ∀ W : Tuple d (Index s), (∀ i ∈ J, W i = atom (a i)) →
    (∀ i ∈ H, W i = B.h) → input p A I x W = 0

def FreeFace (B : TopFan s o) (J : Finset (Idx d)) (a : Word d (Index s)) : Prop :=
  Set.InjOn a (J : Set (Idx d)) ∧
    ∃ y ∈ B.D.K B.h, ∀ i ∈ J, a i ∈ active B.D.L B.h y

def signed (p : ChamberPolar B.D) (A : T → Tuple d (Index s))
    (I J H : Finset (Idx d)) (a : Word d (Index s)) (x : T → ℝ)
    (b : Idx d → Idx d) :=
  (-1 : ℝ)^I.card * ∑ t, x t * input p A I x
    (J.piecewise (atoms a) (H.piecewise (fun _ => B.h) (fun i => A t (b i))))

def Primitive (p : ChamberPolar B.D) (A : T → Tuple d (Index s))
    (I J H R : Finset (Idx d)) (a : Word d (Index s)) (x : T → ℝ) : Prop :=
  ∀ k ∈ R, ZeroOn p A I J (insert k H) a x

def HR (p : ChamberPolar B.D) (m : ℕ) : Prop :=
  ∀ {T : Type} [Fintype T] (A : T → Tuple d (Index s))
    {I J H R : Finset (Idx d)} {a : Word d (Index s)}, Frame I J H R →
    2 * I.card + H.card = m → FreeFace B J a →
    ∀ x, Primitive p A I J H R a x → ¬ ZeroOn p A I J ∅ a x →
      ∀ b, Set.BijOn b (R : Set (Idx d)) (I : Set (Idx d)) → 0 < signed p A I J H a x b

def HL (p : ChamberPolar B.D) (m : ℕ) : Prop :=
  ∀ {T : Type} [Fintype T] (A : T → Tuple d (Index s))
    {I J H R : Finset (Idx d)} {a : Word d (Index s)}, Frame I J H R →
    2 * I.card + H.card = m → FreeFace B J a →
    ∀ x, ZeroOn p A I J H a x → ZeroOn p A I J ∅ a x

theorem Frame.move (e : Frame I J H R) (hj : j ∈ H) :
    Frame I (insert j J) (H.erase j) R := by
  have hi := disjoint_right.mp e.ih hj
  refine ⟨by simp [e.ij,hi],Disjoint.mono_right (erase_subset _ _) e.ih,
    disjoint_insert_left.mpr ⟨notMem_erase _ _,Disjoint.mono_right (erase_subset j H) e.jh⟩,?_,e.card⟩
  rw [e.rest]
  congr 1
  ext i
  simp only [mem_union,mem_insert,mem_erase]
  grind

theorem Frame.copy (e : Frame I J H R) :
    ∃ b, Set.BijOn b (R : Set (Idx d)) (I : Set (Idx d)) := by
  let f := equivOfCardEq e.card
  let b (i : Idx d) := if h : i ∈ R then (f ⟨i,h⟩).val else 0
  have hb (i : ↥R) : b i.val = (f i).val := dite_eq_left i.property
  refine ⟨b,fun i hi => (hb ⟨i,hi⟩).symm ▸ (f ⟨i,hi⟩).property,?_,?_⟩
  · intro i hi j hj he
    exact congrArg Subtype.val (f.injective (Subtype.ext
      ((hb ⟨i,hi⟩).symm.trans (he.trans (hb ⟨j,hj⟩)))))
  intro i hi
  exact ⟨_,(f.symm ⟨i,hi⟩).property,(hb _).trans (congrArg Subtype.val (f.apply_symm_apply _))⟩

end AlgebraicLifting.GTheorem.McMullen
