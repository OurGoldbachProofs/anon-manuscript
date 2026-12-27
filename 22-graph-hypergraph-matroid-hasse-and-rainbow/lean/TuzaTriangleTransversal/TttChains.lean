import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

-- Augmented simplicial chains in characteristic two. Degree is counted by vertices.
abbrev BinaryChain (X : Type) := Finset X →₀ ZMod 2

variable {X Y : Type}

noncomputable def atom (s : Finset X) : BinaryChain X := Finsupp.single s 1

noncomputable def liftChain (f : Finset X → BinaryChain Y) :
    BinaryChain X →ₗ[ZMod 2] BinaryChain Y := Finsupp.linearCombination _ f

theorem lift_atom (f : Finset X → BinaryChain Y) (s : Finset X) :
    liftChain f (atom s) = f s := by
  rw [liftChain,atom,Finsupp.linearCombination_single,one_smul]

theorem cancelChain (c : BinaryChain X) : c + c = 0 := by
  ext s
  rw [Finsupp.add_apply,CharTwo.add_self_eq_zero,Finsupp.zero_apply]

def Spanned (P : Finset X → Prop) (c : BinaryChain X) : Prop :=
  ∀ R : BinaryChain X → Prop, R 0 → (∀ v w, R v → R w → R (v+w)) →
    (∀ s, P s → R (atom s)) → R c

variable {P Q : Finset X → Prop} {c d : BinaryChain X}

theorem span_atom {s : Finset X} (hs : P s) : Spanned P (atom s) :=
  fun _ _ _ h => h s hs

theorem span_zero : Spanned P 0 := fun _ h _ _ => h

theorem Spanned.plus (hc : Spanned P c) (hd : Spanned P d) : Spanned P (c + d) :=
  fun R h a b => a _ _ (hc R h a b) (hd R h a b)

theorem span_sum {I : Type} {s : Finset I} {f : I → BinaryChain X}
    (h : ∀ i ∈ s, Spanned P (f i)) : Spanned P (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Spanned.plus) span_zero h

theorem Spanned.map {T : Finset Y → Prop} (hc : Spanned P c)
    (f : BinaryChain X →ₗ[ZMod 2] BinaryChain Y)
    (h : ∀ s, P s → Spanned T (f (atom s))) : Spanned T (f c) :=
  hc (fun x => Spanned T (f x)) (by rw [map_zero]; exact span_zero)
    (fun v w hv hw => by rw [map_add]; exact hv.plus hw) h

theorem Spanned.weaken (hc : Spanned P c) (h : ∀ s, P s → Q s) : Spanned Q c :=
  hc (Spanned Q) span_zero (fun _ _ => Spanned.plus) (fun s hs => span_atom (h s hs))

theorem Spanned.eq_on (hc : Spanned P c)
    (f g : BinaryChain X →ₗ[ZMod 2] BinaryChain Y)
    (h : ∀ s, P s → f (atom s) = g (atom s)) : f c = g c :=
  hc (fun x => f x = g x) (by simp) (fun v w hv hw => by simp only [map_add,hv,hw]) h

variable [DecidableEq X] [DecidableEq Y]

noncomputable def boundary : BinaryChain X →ₗ[ZMod 2] BinaryChain X :=
  liftChain fun s => ∑ x ∈ s, atom (s.erase x)

noncomputable def cone (x : X) : BinaryChain X →ₗ[ZMod 2] BinaryChain X :=
  liftChain fun s => if x ∈ s then 0 else atom (insert x s)

theorem boundary_atom (s : Finset X) :
    boundary (atom s) = ∑ x ∈ s, atom (s.erase x) := lift_atom ..

theorem boundary_empty : boundary (atom (∅ : Finset X)) = 0 := by simp [boundary_atom]

theorem cone_atom (x : X) (s : Finset X) :
    cone x (atom s) = if x ∈ s then 0 else atom (insert x s) := lift_atom ..

theorem boundary_insert {x : X} {s : Finset X} (hx : x ∉ s) :
    boundary (atom (insert x s)) = atom s + cone x (boundary (atom s)) := by
  rw [boundary_atom,Finset.sum_insert hx,Finset.erase_insert hx,boundary_atom,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : x ≠ i := fun h => hx (h.symm ▸ hi)
  rw [Finset.erase_insert_of_ne h,cone_atom,ite_eq_right
    (fun he => hx (Finset.mem_erase.mp he).2)]

theorem cone_identity (x : X) (z : BinaryChain X) :
    boundary (cone x z) + cone x (boundary z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add]
    rw [add_add_add_comm,hu,hv]
  | single s b =>
    suffices h : boundary (cone x (atom s)) + cone x (boundary (atom s)) = atom s by
      have he : Finsupp.single s b = b • atom s := by
        ext
        simp [atom,Finsupp.single_apply]
      rw [he,map_smul,map_smul,map_smul,map_smul,← smul_add,h]
    by_cases hx : x ∈ s
    · rw [cone_atom,ite_eq_left hx,map_zero,zero_add,boundary_atom,map_sum,
        Finset.sum_eq_single_of_mem x hx]
      · rw [cone_atom,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase hx]
      · intro y _ hy
        rw [cone_atom,ite_eq_left (Finset.mem_erase.mpr ⟨hy.symm,hx⟩)]
    · rw [cone_atom,ite_eq_right hx,boundary_insert hx,add_assoc,cancelChain,add_zero]

theorem twice_atom (s : Finset X) : boundary (boundary (atom s)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [boundary_empty]
  | @insert x s h ih =>
    rw [boundary_insert h,map_add]
    have he := cone_identity x (boundary (atom s))
    rw [ih,map_zero,add_zero] at he
    rw [he,cancelChain]

noncomputable def pushChain (f : X → Y) : BinaryChain X →ₗ[ZMod 2] BinaryChain Y := by
  classical
  exact liftChain fun s => if Set.InjOn f (↑s : Set X) then atom (s.image f) else 0

omit [DecidableEq X] in
theorem push_atom (f : X → Y) (s : Finset X) [Decidable (Set.InjOn f (↑s : Set X))] :
    pushChain f (atom s) = if Set.InjOn f (↑s : Set X) then atom (s.image f) else 0 := by
  classical
  unfold pushChain
  rw [lift_atom]
  split <;> simp_all

theorem push_cone (f : X → Y) (x : X) (z : BinaryChain X) :
    pushChain f (cone x z) = cone (f x) (pushChain f z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | single s b =>
    have he : Finsupp.single s b = b • atom s := by
      ext
      simp [atom,Finsupp.single_apply]
    rw [he,map_smul,map_smul,map_smul,map_smul,cone_atom,push_atom]
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx,map_zero]
      split
      · rw [cone_atom,ite_eq_left (Finset.mem_image_of_mem _ hx)]
      · rw [map_zero]
    · have eq : Set.InjOn f (↑(insert x s) : Set X) ↔ Set.InjOn f (s : Set X) ∧ f x ∉ s.image f := by
        rw [Finset.coe_insert,Set.injOn_insert hx,← Finset.coe_image,Finset.mem_coe]
      rw [ite_eq_right hx,push_atom, Finset.image_insert]
      by_cases hi : Set.InjOn f (s : Set X)
      · rw [ite_eq_left hi,cone_atom]
        split <;> split <;> grind
      · rw [ite_eq_right hi,ite_eq_right (mt (fun h => (eq.mp h).1) hi),map_zero]

theorem push_boundary (f : X → Y) (s : Finset X) :
    pushChain f (boundary (atom s)) = boundary (pushChain f (atom s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundary_empty,push_atom]
  | @insert x s h ih =>
    rw [boundary_insert h,← show cone x (atom s) = atom (insert x s) by
      rw [cone_atom,ite_eq_right h],map_add,push_cone,push_cone,ih]
    have he := cone_identity (f x) (pushChain f (atom s))
    conv_lhs =>
      lhs
      rw [← he]
    rw [add_assoc,cancelChain,add_zero]

end TuzaTriangleTransversal
