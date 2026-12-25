import GraphMatroidFrontierCore.Lifts
namespace GraphMatroidFrontier
open Function
variable {F A : Type} [Field F] [AddCommGroup A] {s : Pattern F} {k : Twist F}

structure Kit (s : Pattern F) (A : Type) [AddCommGroup A] where
  sh : A → Shift F
  ok : ∀ u, Fits s (sh u)
  row : ∀ u v x, (sh (u+v)).r x = (sh u).r x + (sh v).r x
  col : ∀ u v y, (sh (u+v)).c y = (sh u).c y + (sh v).c y

theorem composition (d : Kit s A) (f : Fiber k s) (a b : A) :
    adjust (d.sh (a+b)) (d.ok _) f =
    adjust (d.sh b) (d.ok _) (adjust (d.sh a) (d.ok _) f) := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    change bump (d.sh (a+b)).c (f.val.val (bump (-(d.sh (a+b)).r) x)) =
      bump (d.sh b).c (bump (d.sh a).c (f.val.val (bump (-(d.sh a).r) (bump (-(d.sh b).r) x))))
    have er : bump (-(d.sh (a+b)).r) x = bump (-(d.sh a).r) (bump (-(d.sh b).r) x) := by
      refine Prod.ext rfl ?_
      simp [bump,d.row,add_assoc]
    rw [er]
    simp [bump,d.col,add_assoc]

def Kit.steps (d : Kit s A) (k : Twist F) : Moves A (Fiber k s) where
  act u := adjust (d.sh u) (d.ok u)
  unit f := by
    refine ⟨0,Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    have hr := d.row 0 0 x.1
    have hc := d.col 0 0 (f.val.val x).1
    simp at hr hc
    change bump _ (f.val.val (bump _ x)) = f.val.val x
    simp [bump,hr,hc]
  rebase a := ⟨Equiv.addLeft a,fun b f => composition d f a b⟩

def Pure (s : Pattern F) (x : V F) : Prop := ∀ y z, s x y → s x z → y = z

def Still (s : Pattern F) (h : Shift F) : Prop :=
  (∀ x, ¬Pure s x → h.r x = 0) ∧ (∀ x y, s x y → h.r x = 0 → h.c y = 0) ∧
  (∀ x y, s x y → h.r x + h.c y = 0 → h.r x = 0)

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem walk {D : Type} (f : K → D) (a : K) (h : a ≠ 0)
    (step : ∀ t, f (t+a) = f t) (u v : K) : f u = f v := by
  have e (n : ℕ) : f (v+n*a) = f v := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,step,ih]
  have t := e ((u-v)/a).val
  rwa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ h,add_sub_cancel] at t

theorem fixedStill {t : Pattern K} {g : Twist K} (d : Kit t A)
    (f : Fiber g t) (u : A) (hu : (d.steps g).act u f = f) : Still t (d.sh u) := by
  have hev (x : V K) (v : K) :
      bump (d.sh u).c (f.val.val (x,v + -(d.sh u).r x)) = f.val.val (x,v) :=
    congrFun (congrArg (fun a : Fiber g t => a.val.val) hu) (x,v)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_contra hn
    apply hx
    intro y z hy hz
    rw [← f.property] at hy hz
    obtain ⟨v,rfl⟩ := hy
    obtain ⟨w,rfl⟩ := hz
    exact walk (fun a => (f.val.val (x,a)).1) _ (neg_ne_zero.mpr hn)
      (fun a => by have hh := congrArg Prod.fst (hev x a); exact hh) v w
  · intro x y hy hx
    rw [← f.property] at hy
    obtain ⟨v,rfl⟩ := hy
    have hh := congrArg Prod.snd (hev x v)
    simpa [bump,hx] using hh

  · intro x y hy hx
    rw [← f.property] at hy
    obtain ⟨v,rfl⟩ := hy
    let r := (d.sh u).r x
    have eq := hev x v
    have hcol := congrArg Prod.fst eq
    have hval := congrArg Prod.snd eq
    simp only [bump] at hcol hval
    rw [hcol] at hval
    have he : op g (x,v + -r) (f.val.val (x,v + -r)) = op g (x,v) (f.val.val (x,v)) := by
      unfold op
      dsimp [r]
      rw [hcol,← hval]
      congr 1
      linear_combination -hx
    have hv : v + -r = v := congrArg Prod.snd (f.val.property.2 he)
    exact neg_eq_zero.mp (add_left_cancel (hv.trans (add_zero v).symm))

theorem kitDvd {t : Pattern K} (g : Twist K) [Finite A] (d : Kit t A)
    (trivial : ∀ u, Still t (d.sh u) → u = 0) :
    Nat.card A ∣ Nat.card (Fiber g t) := by
  let m := d.steps g
  have law (u v : A) (f : Fiber g t) : m.act (u+v) f = m.act v (m.act u f) := by
    exact composition d f u v
  apply m.free
  intro f u v he
  apply sub_eq_zero.mp
  apply trivial
  apply fixedStill d f
  obtain ⟨w,hw⟩ := m.unit f
  change m.act (u-v) f = f
  rw [sub_eq_add_neg,law,show m.act u f = m.act v f from he,← law,add_neg_cancel]
  calc
    m.act 0 f = m.act 0 (m.act w f) := by rw [hw]
    _ = f := by rw [← law,add_zero,hw]

theorem neighbor {s : Pattern F} (f : Fiber k s) (x : V F) : ∃ y, s x y :=
  ⟨_,onSupport f (x,0)⟩

theorem colHit [Finite F] (f : Fiber k s) (y : V F) : ∃ x, s x y := by
  obtain ⟨x,h⟩ := Finite.surjective_of_injective f.val.property.1 (y,0)
  exact ⟨x.1,(congrFun (congrFun f.property x.1) _).mp ⟨x.2,congrArg Prod.fst h⟩⟩

theorem symHit [Finite F] (f : Fiber k s) (z : V F) : ∃ x y, s x y ∧ x+y=z := by
  obtain ⟨x,h⟩ := Finite.surjective_of_injective f.val.property.2 (z,0)
  exact ⟨_,_,onSupport f x,congrArg Prod.fst h⟩

theorem pureSame [Finite F] (f : Fiber k s) {x y : V F} (hx : Pure s x) (h : s x y)
    (b : F) : ∃ r, f.val.val (x,r) = (y,b) := by
  have he (a : F) : (f.val.val (x,a)).1 = y := hx _ _ (onSupport f (x,a)) h
  have hi : Injective (fun a => (f.val.val (x,a)).2) := by
    intro a c e
    exact congrArg Prod.snd (f.val.property.1
      (show f.val.val (x,a) = f.val.val (x,c) from Prod.ext ((he a).trans (he c).symm) e))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi b
  exact ⟨a,Prod.ext (he a) ha⟩

theorem uniquePure [Finite F] (f : Fiber k s) {x x' y : V F} (hx : Pure s x) (h : s x y)
    (h' : s x' y) : x = x' := by
  rw [← f.property] at h'
  obtain ⟨a,rfl⟩ := h'
  obtain ⟨b,hb⟩ := pureSame f hx h (f.val.val (x',a)).2
  exact congrArg Prod.fst (f.val.property.1 (show f.val.val (x,b) = f.val.val (x',a) from hb))

end GraphMatroidFrontier
