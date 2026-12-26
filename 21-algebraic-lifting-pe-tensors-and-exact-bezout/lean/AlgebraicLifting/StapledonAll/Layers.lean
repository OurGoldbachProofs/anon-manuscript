import AlgebraicLifting.HStarV7.Stapledon

/-! Keep the height of the centre ray, and peel only the other rays.
The ambient coordinates use the dilated polytope. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

variable {β ι : Type} [Fintype β] {l : ℕ}

def expand (l : ℕ) : Grid ι →+ Grid ι where
  toFun y := (y.1,l • y.2)
  map_zero' := by simp
  map_add' y z := by simp [smul_add]

theorem expand_inj (hl : 0 < l) : Function.Injective (expand (ι := ι) l) := by
  rintro ⟨t,x⟩ ⟨s,y⟩ h
  obtain ⟨ht,he⟩ := Prod.mk.inj (show (t,l • x) = (s,l • y) from h)
  refine Prod.ext ht (funext fun i => ?_)
  have hi := congrFun he i
  rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by positivity : (l:ℤ) ≠ 0) hi

structure Layer (β ι : Type) [Fintype β] (l : ℕ) where
  F : Frame β ι
  c : β
  v : β → ℝ
  pos : 0 < l
  good : ∀ i, v i ≠ 0
  up : 0 < v c
  scaled : ∀ i, i ≠ c → ∃ z : ι → ℤ, l • z = F.vertices i

namespace Layer
variable (L : Layer β ι l) (R : ℝ → Prop)

def u (y : Grid ι) : β → ℝ := L.F.coord (castGrid (expand l y))

def Cell (t : ℕ) := {x : Grid ι // x.1 = (t:ℤ) ∧ ∀ i, side (L.v i) (L.u x i)}

def Slice (t : ℕ) := {x : L.Cell t // R (L.u x.val L.c)}

abbrev rim := {i : β // i ≠ L.c}

def Box := {y : Grid ι // side (L.v L.c) (L.u y L.c) ∧ R (L.u y L.c) ∧
    ∀ i, i ≠ L.c → window (L.v i) (L.u y i)}

theorem nonneg (y : Grid ι) (h : ∀ i, side (L.v i) (L.u y i)) :
    0 ≤ y.1 := by
  have hx := (sum_nonneg (s := univ) (fun i _ => (h i).1)).trans_eq
    (L.F.height (castGrid (expand l y)))
  exact_mod_cast (show (0:ℝ) ≤ y.1 from hx)

theorem box_sides (y : L.Box R) : ∀ i, side (L.v i) (L.u y.val i) := by
  intro i
  by_cases hi : i = L.c
  · rw [hi]; exact y.property.1
  exact (y.property.2.2 i hi).1

variable [Fintype ι]

instance (t : ℕ) : Finite (L.Cell t) := by
  let f : L.Cell t → L.F.Slice L.v t :=
    fun x => ⟨expand l x.val,x.property.1,x.property.2⟩
  let _ : Finite (L.F.Slice L.v t) := Finite.of_equiv _ (L.F.split L.good t).some
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (expand_inj L.pos (congrArg Subtype.val h))

instance (t : ℕ) : Finite (L.Slice R t) := by unfold Slice; infer_instance

theorem finite_box (hr : ∀ r, R r → r ≤ l) : Finite (L.Box R) := by
  let K := Set.Icc (0 : β → ℝ) (fun _ => (l:ℝ))
  have hc : IsCompact K := isCompact_Icc
  have hc' := castGrid_closed.isCompact_preimage
    (hc.image L.F.coord.symm.toLinearMap.continuous_of_finiteDimensional)
  let T := castGrid ⁻¹' (L.F.coord.symm '' K)
  have hf : T.Finite := hc'.finite_of_discrete
  let f : L.Box R → T := fun y => ⟨expand l y.val,L.u y.val,
    ⟨fun i => (L.box_sides R y i).1,fun i => by
      by_cases hi : i = L.c
      · subst i; exact hr _ y.property.2.1
      exact (sub_nonneg.mp (y.property.2.2 i hi).2.1).trans
        (show (1:ℝ) ≤ l by exact_mod_cast L.pos)⟩,L.F.coord.symm_apply_apply _⟩
  let _ := hf.fintype
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (expand_inj L.pos (congrArg Subtype.val h))

omit [Fintype ι] in
theorem outer_shift (n : L.rim → ℕ) :
    ∃ w : Grid ι, w.1 = ∑ i, (n i:ℤ) ∧ L.u w L.c = 0 ∧
      ∀ i : L.rim, L.u w i = n i := by
  choose z hz using fun i : L.rim => L.scaled i i.property
  let w := ∑ i : L.rim, n i • ((1:ℤ),z i)
  have e (j : β) : L.u w j =
      ∑ i : L.rim, (n i:ℝ) * (if j = i.val then 1 else 0) := by
    rw [u,show w = _ from rfl,map_sum,map_sum,map_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [map_nsmul,map_nsmul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
    change (n i:ℝ) * L.F.coord (vertex (l • z i)) j = _
    rw [hz,barycentric]
  refine ⟨w,?_,?_,fun i => ?_⟩
  · simp [w,Prod.fst_sum]
  · rw [e]
    exact sum_eq_zero fun i _ => by rw [ite_eq_right i.property.symm,mul_zero]
  rw [e,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  rw [ite_eq_right (show i.val ≠ j.val from fun h => hj (Subtype.ext h.symm)),mul_zero]

def move (n : L.rim → ℕ) := (L.outer_shift n).choose

omit [Fintype ι] in
theorem split_card [Fintype (L.Box R)] (t : ℕ) :
    Nat.card (L.Slice R t) =
      ∑ y : L.Box R, Nat.card (Parts L.rim ((t : ℤ) - y.val.1)) := by
  have hm (n) : (L.move n).1 = ∑ i, (n i:ℤ) ∧ L.u (L.move n) L.c = 0 ∧
      ∀ i : L.rim, L.u (L.move n) i = n i := (L.outer_shift n).choose_spec
  have add (x y : Grid ι) (i : β) : L.u (x+y) i = L.u x i + L.u y i := by
    simp [u]
  have sub (x y : Grid ι) (i : β) : L.u (x-y) i = L.u x i - L.u y i := by
    simp [u]
  let f : (Σ y : L.Box R, Parts L.rim ((t : ℤ) - y.val.1)) → L.Slice R t :=
    fun ⟨y,n⟩ => ⟨⟨y.val + L.move n.val,by
      rw [Prod.fst_add,(hm _).1,n.property,add_sub_cancel]
    ,by
      intro i
      rw [add]
      by_cases hi : i = L.c
      · subst i; rw [(hm _).2.1,add_zero]; exact y.property.1
      rw [(hm _).2.2 ⟨i,hi⟩]
      have hy := (y.property.2.2 i hi).1
      exact ⟨add_nonneg hy.1 (Nat.cast_nonneg _),fun h => hy.2
        (le_antisymm (by linarith [Nat.cast_nonneg (α := ℝ) (n.val ⟨i,hi⟩)]) hy.1)⟩⟩,by
        rw [add,(hm _).2.1,add_zero]; exact y.property.2.1⟩
  rw [←Nat.card_sigma]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨y,n⟩ ⟨z,m⟩ he
    have he' : y.val + L.move n.val = z.val + L.move m.val :=
      congrArg (fun a => a.val.val) he
    have hnm : n.val = m.val := by
      funext i
      have h := congrArg (fun x => L.u x i) he'
      rw [add,add,(hm _).2.2 i,(hm _).2.2 i] at h
      exact (y.property.2.2 _ i.property).unique (z.property.2.2 _ i.property) h
    have hyz : y = z := Subtype.ext (add_right_cancel (by rw [hnm] at he'; exact he'))
    subst z
    rw [show n = m from Subtype.ext hnm]
  rintro ⟨⟨x,ht,hx⟩,ha⟩
  choose n hn using fun i : L.rim => window.peel (L.good i) (hx i)
  let y : L.Box R := ⟨x-L.move n,by
    rw [sub,(hm _).2.1,sub_zero]
    refine ⟨hx _,ha,fun i hi => ?_⟩
    rw [sub,(hm _).2.2 ⟨i,hi⟩]
    exact hn _⟩
  have h : ∑ i, (n i : ℤ) = t - y.val.1 := by
    change ∑ i, (n i : ℤ) = t - (x.1-(L.move n).1)
    rw [ht,sub_sub_cancel,(hm _).1]
  exact ⟨⟨y,⟨n,h⟩⟩,Subtype.ext (Subtype.ext (sub_add_cancel _ _))⟩

end Layer
end AlgebraicLifting.StapledonAll
