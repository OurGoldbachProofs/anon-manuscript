import GraphMatroidUltimateCore.CubePower
import GraphMatroidUltimateCore.CubeMixed

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem cubePeriod {s : Pattern (ZMod p)} {k : Twist (ZMod p)}
    (f : Fiber k s) (x y z : V K) (hy : s x y) (hz : s x z) (ne : y.2 ≠ z.2)
    (h : K) (b : V K) (hb : b.2 = 0)
    (step : ∀ t, s x t → s x (loc h b t)) : h = 0 ∧ b = 0 := by
  have eq (y z : V K) (u : s x y) (w : s x z) (n : y.2 ≠ z.2) :
      h*y.2+b.1 = 0 := by
    by_contra hn
    let g (i : K) : V K := (y.1+i*(h*y.2+b.1),y.2)
    have hi : Injective g := by
      intro i j e
      exact mul_right_cancel₀ hn (add_left_cancel
        (show y.1+i*(h*y.2+b.1) = y.1+j*(h*y.2+b.1) from congrArg Prod.fst e))
    have gs (i : K) : s x (g i) → s x (g (i+1)) := by
      rw [show g (i+1) = loc h b (g i) by ext <;> simp [g,loc,skew,hb]; ring]
      exact step _
    obtain ⟨i,rfl⟩ := fullProgression f g hi (by simpa [g] using u) gs z w
    exact n rfl
  have hy' := eq y z hy hz ne
  have hz' := eq z y hz hy ne.symm
  have hn : h = 0 := (mul_eq_zero.mp
    (show h*(y.2-z.2)=0 by linear_combination hy' - hz')).resolve_right (sub_ne_zero.mpr ne)
  exact ⟨hn,Prod.ext (by simpa [hn] using hy') hb⟩

theorem cubeFix (hp : 5 ≤ p) (v : K) (hv : v ≠ 0)
    (f : MapSet (factor 0 v)) (good : CubeGood v f) :
    ∃ x : V K, ∀ (h l m u w : K) (a b : V K),
      (∀ t, f.val (cubeStep v h l (m+a.1) u a t) =
        cubeStep v h (l+b.2) (m+b.2*h) w b (f.val t)) →
      a.2=0 ∧ ((loc h a x).1=x.1 → h=0 ∧ l=0 ∧ m=0 ∧ u=0 ∧ w=0 ∧ a=0 ∧ b=0) := by
  let F : Fiber (factor 0 v) (pattern f) := ⟨f,rfl⟩
  obtain ⟨x,y,z,hy,hz,ne⟩ := cubeMixedHeight hp F good
  refine ⟨x,?_⟩
  intro h l m u w a b hf
  have shift (t : Point K) :
      f.val (t.1,t.2+v*a.2) = ((f.val t).1,(f.val t).2+v*b.2) := by
    have e := Function.Semiconj.iterate_right (show Function.Semiconj f.val
      (cubeStep v h l (m+a.1) u a) (cubeStep v h (l+b.2) (m+b.2*h) w b) from hf) p t
    rw [cubeIterate hp,cubeIterate hp] at e
    exact e
  have ha : a.2 = 0 := by
    by_contra n
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨j,rfl⟩ := hz
    have he := walk (fun t => (f.val (x,t)).1) _ (mul_ne_zero hv n)
      (fun t => by have d := congrArg Prod.fst (shift (x,t)); exact d) i j
    exact ne (congrArg Prod.snd he)
  have hb : b.2 = 0 := by
    have e := shift 0
    rw [ha,mul_zero,add_zero,Prod.mk.eta] at e
    have b0 : v*b.2 = 0 := add_left_cancel ((congrArg Prod.snd e).symm.trans (add_zero _).symm)
    exact (mul_eq_zero.mp b0).resolve_left hv
  refine ⟨ha,fun hx => ?_⟩
  have he : loc h a x = x := Prod.ext hx (by simp [loc,skew,ha])
  obtain ⟨rfl,rfl⟩ := cubePeriod F x y z hy hz ne h b hb (by
    rintro _ ⟨i,rfl⟩
    have e := congrArg Prod.fst (hf (x,i))
    change (f.val (loc h a x,_)).1 = loc h b (f.val (x,i)).1 at e
    rw [he] at e
    exact ⟨_,e⟩)
  have a0 : a = 0 := by simpa [loc,skew] using he
  subst a
  have noCarry (t : K) : spill t 0 = 0 := by simp [spill,Nat.div_eq_of_lt t.val_lt]
  have shift' (r : V K) (i : K) :
      (f.val (r,i+(u+dot (l,m) r))).1 = (f.val (r,i)).1 := by
    have e := congrArg Prod.fst (hf (r,i))
    simpa [cubeStep,loc_zero,noCarry,dot,add_comm,add_left_comm,add_assoc] using e
  obtain ⟨rfl,e⟩ := cubeAffine hp F good u (l,m) false (by
    intro r hn
    refine ⟨r,?_,rfl⟩
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact walk (fun t => (f.val (r,t)).1) _ hn (shift' r) i j)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have hw : w = 0 := by
    have e' := congrArg Prod.snd (hf 0)
    simp [cubeStep,loc_zero,noCarry] at e'
    exact add_left_cancel (e'.symm.trans (add_zero _).symm)
  simp [hw]

end GraphMatroidUltimate
