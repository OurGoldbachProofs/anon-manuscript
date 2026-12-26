import GraphMatroidApexCore.Screws

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

variable {C : Cover p G Q} {S : Support Q} [AddCommGroup A] (D : Characters p Q A)
    [Finite Q]
theorem untwisted (n : Nat.card Q = p^3) (hp : 3 ≤ p) (f : Layer C S) (few : Few S) (rig : Rigid S)
    (a b : G) (h : ∀ x, f.val.val (a*x) = f.val.val x*b)
    (H : Subgroup G) (small : ∀ t ∈ H, t^p=1 → C.π t=1)
    (ha : a ∈ H) (k : ℕ) (hk : a^(p^k)=1) : a = 1 := by
  induction k generalizing a b with
  | zero => simpa using hk
  | succ k ih =>
    have e (m : ℕ) (x : G) : f.val.val (a^m*x) = f.val.val x*b^m := by
      induction m with
      | zero => simp
      | succ m im => rw [pow_succ' a,mul_assoc,h,im,pow_succ,mul_assoc]
    have ap := ih (a^p) (b^p) (e p) (pow_mem ha _) (by rw [← pow_mul,← pow_succ',hk])
    obtain ⟨i,hi⟩ := C.lift (show C.π 1 = C.π a by rw [map_one,small _ ha ap])
    rw [mul_one] at hi
    subst a
    by_contra ha'
    have ne : i ≠ 0 := fun z => ha' (by rw [z,C.zero])
    have bp : C.π b = 1 := by
      apply rig
      intro x y e
      rw [← f.property] at e
      obtain ⟨u,rfl,rfl⟩ := e
      have s := edge f (C.z i*u)
      rwa [h,map_mul,C.kill,one_mul,map_mul] at s
    have pure (x : Q) : Pure S x := by
      obtain ⟨u,rfl⟩ := C.onto x
      exact onePure f u i ne (fun v _ => by rw [h,map_mul,bp,mul_one])
    have d := Nat.card_le_card_of_injective (fun x => (⟨x,pure x⟩ : {x // Pure S x}))
      (fun _ _ e => congrArg Subtype.val e)
    rw [n] at d
    exact (by decide : ¬(27 < 9)) (lt_of_le_of_lt ((Nat.pow_le_pow_left hp 3).trans d) few)

variable [Finite G]
theorem fixedUnique (n : Nat.card Q = p^3) (ng : Nat.card G = p^4)
    (hp : 3 ≤ p) (H : Subgroup G) (small : ∀ t ∈ H, t^p=1 → C.π t=1)
    (f : Layer C S) (few : Few S) (rig : Rigid S) (l : A) (a b : G) (ha : a ∈ H)
    (fix : Fixed C D f.val l a b) : l = 0 ∧ a = 1 ∧ b = 1 := by
  have ap := untwisted n hp f few rig (a^p) (b^p) (iterate D hp _ l a b fix)
    H small (pow_mem ha _) 3 (by rw [← pow_mul,← pow_succ',← ng]; exact pow_card_eq_one')
  have za := small a ha ap
  have zb : C.π b = 1 := by
    apply rig
    intro x y e
    rw [← f.property] at e
    obtain ⟨t,rfl,rfl⟩ := e
    have s := edge f (twist C D l a 1 t)
    rw [fix t,appliedπ,appliedπ,za,map_one,one_mul,mul_one,one_mul] at s
    exact s
  obtain ⟨i,hi⟩ := C.lift (show C.π 1 = C.π a by rw [map_one,za])
  obtain ⟨j,hj⟩ := C.lift (show C.π 1 = C.π b by rw [map_one,zb])
  rw [mul_one] at hi hj
  subst a b
  have e := quietEq f (fun x => D.ev l x+i) (fun y => D.ev l y+j) (by
    intro x
    have t := fix x
    rw [twistVal,twistVal,mul_one,one_mul,← mul_assoc,← C.add,
      ← (C.central j _).eq,← mul_assoc,← C.add] at t
    exact t)
  have all : ∀ z, D.ev l z+(i+j) = 0 := by
    apply onMixed hp n f few
    · intro x y he hn
      obtain ⟨r,c⟩ := (e x y he).2 hn
      dsimp only at r c
      rw [D.prod,add_add_add_comm,r,c,add_zero]
    · intro x y; simp [D.prod]; abel
  have z : i+j = 0 := by simpa using all 1
  have hl := D.sep l (by simpa [z] using all)
  subst l
  obtain ⟨y,hy⟩ := hasRow f 1
  have hi : i = 0 := by simpa using (e _ _ hy).1 (by simpa using z)
  rw [hi,zero_add] at z
  simp [hi,z,C.zero]

attribute [local instance] turns
include D in
theorem freeCycle [Finite A] (n : Nat.card Q = p^3) (ng : Nat.card G = p^4)
    (hp : 3 ≤ p) (H : Subgroup G) (closed : ∀ t, C.z t ∈ H)
    (small : ∀ t ∈ H, t^p=1 → C.π t=1)
    (size : Nat.card A * Nat.card H = p^5) : p^9 ∣ Total G := by
  apply regular hp n C
  intro S _ few rig
  let I := A × H × G
  let act (i : I) (f : Bundle C S) : Bundle C S :=
    ⟨_,changeMem D i.1 i.2.1.val i.2.2 f⟩
  let join (i j : I) : I :=
    (i.1+j.1,⟨C.z (D.ev i.1 (C.π j.2.1))*(i.2.1.val*j.2.1.val),
      H.mul_mem (closed _) (H.mul_mem i.2.1.property j.2.1.property)⟩,
      C.z (D.ev i.1 (C.π j.2.2))*(j.2.2*i.2.2))
  let o : I := (0,1,1)
  have id (f : Bundle C S) : act o f = f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    change (changeMap C D 0 1 1 f.val).val x = _
    simpa [twistVal,C.zero] using changeVal (C:=C) D 0 1 1 x f.val
  have comp (i j : I) (f : Bundle C S) : act i (act j f) = act (join i j) f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    obtain ⟨u,rfl⟩ := (twist C D i.1 i.2.1.val 1).surjective x
    obtain ⟨v,rfl⟩ := (twist C D j.1 j.2.1.val 1).surjective u
    dsimp only [act,join]
    rw [changeVal,changeVal,twice,twice,map_one,D.eone,add_zero,mul_one,mul_one,changeVal]
    simp only [zero_add,one_mul,twistVal]
    simp only [mul_assoc]
    rw [(C.central _ (f.val.val v)).left_comm]
  have canc (k i j : I) (e : join k i = join k j) : i=j := by
    have a : i.1 = j.1 := add_left_cancel (congrArg Prod.fst e)
    have b := congrArg (fun t : I => t.2.1.val) e
    have c := congrArg (fun t : I => t.2.2) e
    dsimp only [join] at b c
    have x := congrArg C.π b
    have y := congrArg C.π c
    simp only [map_mul,C.kill,one_mul,mul_right_inj,mul_left_inj] at x y
    rw [x] at b
    rw [y] at c
    exact Prod.ext a (Prod.ext (Subtype.ext (mul_left_cancel (mul_left_cancel b)))
      (mul_right_cancel (mul_left_cancel c)))
  have fix (i : I) (f : Bundle C S) (e : act i f = f) : i = o := by
    obtain ⟨hf,hr⟩ := sameQuality (orbit_eq_iff.mp f.property) few rig
    have a := fixedUnique D n ng hp H small (⟨f.val,rfl⟩ : Layer C (traceOf C f.val))
      hf hr i.1 i.2.1.val i.2.2 i.2.1.property (by
        intro x
        have w := changeVal (C:=C) D i.1 i.2.1.val i.2.2 x f.val
        change (act i f).val.val _ = _ at w
        rw [e] at w
        exact w)
    exact Prod.ext a.1 (Prod.ext (Subtype.ext a.2.1) a.2.2)
  have sz : Nat.card I = p^9 := by
    rw [show Nat.card I = Nat.card A*(Nat.card H*Nat.card G) by simp [I,Nat.card_prod],
      ← mul_assoc,size,ng,← pow_add]
  rw [← sz]
  apply packets act (fun f => ⟨_,id f⟩) (fun i j f => ⟨_,comp i j f⟩)
  intro f i j e
  obtain ⟨k,hk⟩ := (Finite.surjective_of_injective (show Injective (fun k => join k i) by
    intro u v he
    have a : u.1 = v.1 := add_right_cancel (congrArg Prod.fst he)
    have b := congrArg (fun t : I => t.2.1.val) he
    have c := congrArg (fun t : I => t.2.2) he
    simp only [join,a,mul_right_inj,mul_left_inj] at b c
    exact Prod.ext a (Prod.ext (Subtype.ext b) c))) o
  apply canc k
  change join k i = o at hk
  rw [hk]
  symm
  apply fix _ f
  change act i f = act j f at e
  rw [← comp,← e,comp,hk,id]

end
end GraphMatroidApex
