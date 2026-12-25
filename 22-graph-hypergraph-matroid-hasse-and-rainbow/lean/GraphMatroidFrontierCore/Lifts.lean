import GraphMatroidFrontierCore.Projection
import Mathlib.Tactic.LinearCombination
namespace GraphMatroidFrontier
open Function
abbrev Point (F : Type) := V F × F
abbrev Twist (F : Type) := V F → V F → F
variable {F : Type} [Field F]

def op (k : Twist F) (x y : Point F) : Point F := (x.1+y.1,x.2+y.2+k x.1 y.1)
abbrev MapSet (k : Twist F) :=
  {f : Point F → Point F // Injective f ∧ Injective fun x => op k x (f x)}
def pattern {k : Twist F} (f : MapSet k) : Pattern F :=
  fun x y => ∃ r, (f.val (x,r)).1 = y
abbrev Fiber (k : Twist F) (s : Pattern F) := {f : MapSet k // pattern f = s}

def liftPoint (t : F) (a : V F) (r : V F → F) (x : Point F) : Point F :=
  (loc t a x.1,x.2+r x.1)

theorem liftBij (t : F) (a : V F) (r : V F → F) : Bijective (liftPoint t a r) := by
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ e
    have h : loc t a x = loc t a y := congrArg Prod.fst e
    obtain rfl := (loc_bij t a).injective h
    exact Prod.ext rfl (add_right_cancel (show u+r x = v+r x from congrArg Prod.snd e))
  · rintro ⟨x,u⟩
    obtain ⟨y,rfl⟩ := (loc_bij t a).surjective x
    exact ⟨(y,u-r y),Prod.ext rfl (sub_add_cancel _ _)⟩

def Compatible (k : Twist F) : Prop := ∀ g : Frame F, ∃ r c z : V F → F,
  ∀ x y, r x + c y + k (loc g.1 g.2.1 x) (loc g.1 g.2.2 y) = k x y + z (x+y)

theorem transport [Finite F] (k : Twist F) (cov : Compatible k)
    (g : Frame F) (s : Pattern F) :
    Nat.card (Fiber k (rotate g s)) = Nat.card (Fiber k s) := by
  obtain ⟨r,c,z,h⟩ := cov g
  let a := Equiv.ofBijective _ (liftBij g.1 g.2.1 r)
  let b := Equiv.ofBijective _ (liftBij g.1 g.2.2 c)
  let d := Equiv.ofBijective _ (liftBij g.1 (g.2.1+g.2.2) z)
  have hop (x y : Point F) : op k (a x) (b y) = d (op k x y) := by
    apply Prod.ext
    · change loc _ _ _ + loc _ _ _ = loc _ _ _
      ext <;> simp [op,loc,skew] <;> ring
    · change x.2 + r x.1 + (y.2 + c y.1) + k (loc g.1 g.2.1 x.1) (loc g.1 g.2.2 y.1) = x.2+y.2+k x.1 y.1 + z (x.1+y.1)
      linear_combination h x.1 y.1
  let act : MapSet k → MapSet k := fun f =>
    ⟨fun x => b.symm (f.val (a x)),
     b.symm.injective.comp (f.property.1.comp a.injective),by
      intro x y e
      apply a.injective
      apply f.property.2
      have e' := congrArg d e
      dsimp only at e'
      rw [← hop,← hop,b.apply_symm_apply,b.apply_symm_apply] at e'
      exact e'⟩
  have hi : Injective act := by
    intro f l he
    apply Subtype.ext
    funext x
    obtain ⟨y,rfl⟩ := a.surjective x
    exact b.symm.injective (congrFun (congrArg Subtype.val he) y)
  symm
  apply sameSize (Equiv.ofBijective act ⟨hi,Finite.surjective_of_injective hi⟩)
  intro f
  have hp : pattern (act f) = rotate g (pattern f) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨u+r x,?_⟩
      exact congrArg Prod.fst (b.apply_symm_apply (f.val (a (x,u)))).symm
    · rintro ⟨u,hu⟩
      refine ⟨u-r x,(loc_bij g.1 g.2.2).injective ?_⟩
      have eq := congrArg Prod.fst (b.apply_symm_apply (f.val (a (x,u-r x))))
      have eg : a (x,u-r x) = (loc g.1 g.2.1 x,u) := Prod.ext rfl (sub_add_cancel _ _)
      exact eq.trans ((congrArg (fun v => (f.val v).1) eg).trans hu)
  change pattern f = s ↔ pattern (act f) = rotate g s
  rw [hp,(rotate_inj g).eq_iff]

structure Shift (F : Type) where
  r : V F → F
  c : V F → F
  z : V F → F

def Fits (s : Pattern F) (h : Shift F) : Prop :=
  ∀ x y, s x y → h.r x + h.c y = h.z (x+y)

def bump (v : V F → F) (x : Point F) : Point F := (x.1,x.2+v x.1)

theorem bumpInj (v : V F → F) : Injective (bump v) := by
  rintro ⟨x,u⟩ ⟨y,w⟩ e
  obtain rfl : x = y := congrArg Prod.fst e
  exact Prod.ext rfl (add_right_cancel (show u+v x = w+v x from congrArg Prod.snd e))

variable {s : Pattern F} {k : Twist F}
theorem onSupport (f : Fiber k s) (x : Point F) : s x.1 (f.val.val x).1 := by
  exact (congrFun (congrFun f.property x.1) _).mp ⟨x.2,rfl⟩

def adjust (h : Shift F) (ok : Fits s h) (f : Fiber k s) : Fiber k s := by
  let a := bump (-h.r)
  let b := bump h.c
  let l := fun x => b (f.val.val (a x))
  have ho (x : Point F) : op k x (l x) = bump h.z (op k (a x) (f.val.val (a x))) := by
    refine Prod.ext rfl ?_
    have eq : h.r x.1 + h.c (f.val.val (a x)).1 = h.z (x.1+(f.val.val (a x)).1) :=
      ok _ _ (onSupport f (a x))
    change x.2+((f.val.val (a x)).2+h.c (f.val.val (a x)).1) + k x.1 (f.val.val (a x)).1 =
      x.2 + -h.r x.1 + (f.val.val (a x)).2 + k x.1 (f.val.val (a x)).1 + h.z (x.1+(f.val.val (a x)).1)
    rw [← eq]
    ring
  refine ⟨⟨l,(bumpInj h.c).comp (f.val.property.1.comp (bumpInj (-h.r))),?_⟩,?_⟩
  · intro x y e
    change op k x (l x) = op k y (l y) at e
    rw [ho,ho] at e
    exact bumpInj (-h.r) (f.val.property.2 (bumpInj h.z e))
  · funext x y
    apply propext
    constructor
    · rintro ⟨u,rfl⟩
      exact onSupport f (a (x,u))
    · intro e
      rw [← f.property] at e
      obtain ⟨u,rfl⟩ := e
      refine ⟨u+h.r x,?_⟩
      have ea : a (x,u+h.r x) = (x,u) := Prod.ext rfl (add_neg_cancel_right _ _)
      exact congrArg (fun v => (f.val.val v).1) ea

end GraphMatroidFrontier
