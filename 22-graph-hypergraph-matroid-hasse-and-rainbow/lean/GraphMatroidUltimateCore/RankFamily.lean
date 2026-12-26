import GraphMatroidApexCore.Center

namespace GraphMatroidUltimate
open GraphMatroidApex Function Subgroup
noncomputable section

variable {G Q : Type*} [CommGroup G] [CommGroup Q] {p : ℕ}

structure RankTower (C : Cover p G Q) (H : Subgroup G) : Prop where
  power : IsPGroup p G
  small : ∀ t ∈ H, t ^ p = 1 → C.π t = 1

theorem rankDualCard (Q A : Type*) [CommGroup Q] [CommGroup A] [Finite Q] [Finite A]
    [IsCyclic A] (hd : Monoid.exponent Q ∣ Nat.card A) : Nat.card (Q →* A) = Nat.card Q := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  have : IsCyclic Aˣ := isCyclic_of_injective (Units.coeHom A) Units.coeHom_injective
  have : HasEnoughRootsOfUnity A (Nat.card A) := by
    refine ⟨⟨a,?_⟩,inferInstance⟩
    rw [← ha]
    exact IsPrimitiveRoot.orderOf a
  have := HasEnoughRootsOfUnity.of_dvd A hd
  exact (Nat.card_congr (toUnits.monoidHomCongrRight (M := Q) (N₁ := A)).toEquiv).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q A)

theorem rankFiniteGroup {U : Type*} [Group U] [Finite U] (S : Set U) (one : 1 ∈ S)
    (mul : ∀ {a b}, a ∈ S → b ∈ S → a*b ∈ S) {x : U} (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h (k : ℕ) : x^k ∈ S := by
    induction k with
    | zero => rwa [pow_zero]
    | succ k ih => rw [pow_succ]; exact mul ih hx
  have e : x ^ (Nat.card U - 1) = x⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_succ, Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']
  rw [← e]
  exact h _

abbrev RankPair (G : Type*) := Equiv.Perm G × Equiv.Perm G
def rankSet (C : Cover p G Q) (H : Subgroup G) : Set (RankPair G) :=
  {g | ∃ (l : Q →* H) (a : H) (b : G), ∀ x : G,
    g.1 x = x * (l (C.π x) : G) * a.val ∧ g.2 x = x * (l (C.π x) : G) * b}

variable (C : Cover p G Q) (H : Subgroup G)

theorem rankClosed {g h : RankPair G} (hg : g ∈ rankSet C H) (hh : h ∈ rankSet C H) :
    g * h ∈ rankSet C H := by
  obtain ⟨l,a,b,hl⟩ := hg
  obtain ⟨m,u,v,hm⟩ := hh
  let k := l.comp (C.π.comp (H.subtype.comp m))
  refine ⟨m*l*k,u*l (C.π u)*a,v*(l (C.π v) : G)*b,?_⟩
  intro x
  change g.1 (h.1 x) = _ ∧ g.2 (h.2 x) = _
  rw [(hl _).1,(hl _).2,(hm _).1,(hm _).2]
  simp only [k,MonoidHom.mul_apply,MonoidHom.comp_apply,Subgroup.subtype_apply,
    map_mul,Subgroup.coe_mul]
  simp only [mul_comm,mul_left_comm,and_self]

def rankGroup [Finite G] : Subgroup (RankPair G) where
  carrier := rankSet C H
  mul_mem' := rankClosed C H
  one_mem' := ⟨1,1,1,by simp⟩
  inv_mem' := rankFiniteGroup (rankSet C H) ⟨1,1,1,by simp⟩ (rankClosed C H)

variable {C H} (t : RankTower C H)

include t in
theorem rankInjective (l : Q →* H) (b : G) :
    Injective fun x => x * (l (C.π x) : G) * b := by
  have triv (x : G) (k : ℕ) (hk : x ^ (p^k) = 1) (e : x * (l (C.π x) : G) = 1) :
      x = 1 := by
    induction k generalizing x with
    | zero => simpa using hk
    | succ k ih =>
      have xp := ih (x^p) (by rw [← pow_mul,← pow_succ',hk])
        (by rw [map_pow,map_pow,Subgroup.coe_pow,← mul_pow,e,one_pow])
      have hx : x ∈ H := by
        rw [eq_inv_of_mul_eq_one_left e]
        exact H.inv_mem (l _).property
      simpa [t.small _ hx xp] using e
  intro x y h
  obtain ⟨n,hn⟩ := t.power (x/y)
  apply div_eq_one.mp
  apply triv _ n hn
  rw [map_div,map_div,Subgroup.coe_div,div_mul_div_comm]
  exact div_eq_one.mpr (mul_right_cancel h)

variable [Finite G]

def rankPerm (t : RankTower C H) (l : Q →* H) (b : G) : Equiv.Perm G :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rankInjective t l b))

def rankPoint (t : RankTower C H) (i : (Q →* H) × H × G) : rankGroup C H :=
  ⟨(rankPerm t i.1 i.2.1.val, rankPerm t i.1 i.2.2), i.1,i.2.1,i.2.2, fun _ => ⟨rfl,rfl⟩⟩

include t in
theorem rankSize : Nat.card (rankGroup C H) = Nat.card (Q →* H) * (Nat.card H * Nat.card G) := by
  rw [← Nat.card_prod,← Nat.card_prod]
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (rankPoint t)
  constructor
  · rintro ⟨l,a,b⟩ ⟨m,u,v⟩ e
    have h (x : G) : x * (l (C.π x) : G) * a.val = x * (m (C.π x) : G) * u.val :=
      congrArg (fun g : rankGroup C H => g.val.1 x) e
    have e' : 1 * (l (C.π 1) : G) * b = 1 * (m (C.π 1) : G) * v :=
      congrArg (fun g : rankGroup C H => g.val.2 1) e
    have au : a = u := Subtype.ext (by simpa using h 1)
    subst u
    refine Prod.ext ?_ (Prod.ext rfl (by simpa using e'))
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := C.onto y
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (h x)))
  · rintro ⟨⟨r,c⟩,l,a,b,h⟩
    refine ⟨(l,a,b),Subtype.ext (Prod.ext (Equiv.ext fun x => (h x).1.symm)
      (Equiv.ext fun x => (h x).2.symm))⟩

def rankAct (t : RankTower C H) (g : rankGroup C H) (f : Maps G) : Maps G :=
  carry g.val.1 g.val.2 f (by
    obtain ⟨l,a,b,h⟩ := g.property
    intro x y e
    apply f.property.2
    apply rankInjective t l (a.val*b)
    rw [(h x).1,(h _).2,(h y).1,(h _).2] at e
    simp only [map_mul,Subgroup.coe_mul]
    exact (show x*f.val x * ((l (C.π x) : G)*(l (C.π (f.val x)) : G)) * (a.val*b) =
      x*(l (C.π x) : G)*a.val * (f.val x*(l (C.π (f.val x)) : G)*b) by ac_rfl).trans
        (e.trans (by ac_rfl)))

theorem rankActVal (g : rankGroup C H) (f : Maps G) (x : G) :
    (rankAct t g f).val (g.val.1 x) = g.val.2 (f.val x) := carried _ _ _ _ _

theorem rankActOne (f : Maps G) : rankAct t 1 f = f := by
  exact Subtype.ext (funext fun x => rankActVal t 1 f x)

theorem rankActMul (g h : rankGroup C H) (f : Maps G) :
    rankAct t g (rankAct t h f) = rankAct t (g*h) f := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨u,rfl⟩ := (g*h).val.1.surjective x
  rw [rankActVal]
  change (rankAct t g _).val (g.val.1 (h.val.1 u)) = _
  rw [rankActVal,rankActVal]
  rfl

end
end GraphMatroidUltimate
