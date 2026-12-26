import GraphMatroidApexCore.Labels

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} 
local notation "K" => ZMod p

variable {C : Cover p G Q} {S : Support Q} {I : Type*}
structure Classes (S : Support Q) (I : Type*) where
  r : Q → I
  c : Q → I
  onto : Surjective r
  same : ∀ x y, S x y → r x = c y



theorem rowClass [Finite G] (f : Layer C S) (r : Q → I) (hr : Surjective r)
    (h : ∀ x w y, S x y → S w y → r x = r w) : Nonempty (Classes S I) := by
  choose g hg using hasCol f
  exact ⟨⟨r,fun y => r (g y),hr, fun x y e => h x _ y e (hg y)⟩⟩

theorem colClass [Finite G] (f : Layer C S) (c : Q → I) (hc : Surjective c)
    (h : ∀ x y w, S x y → S x w → c y = c w) : Nonempty (Classes S I) := by
  choose g hg using hasRow f
  refine ⟨⟨fun x => c (g x),c,?_,fun x y e => h x _ y (hg x) e⟩⟩
  intro i
  obtain ⟨y,rfl⟩ := hc i
  obtain ⟨x,hx⟩ := hasCol f y
  exact ⟨x,h x _ y (hg x) hx⟩

variable [Fact p.Prime]
theorem pureUnique (f : Layer C S) {x w y : Q} (hx : Pure S x) (hy : S x y) (hw : S w y) :
    x = w := by
  rw [← f.property] at hy hw
  obtain ⟨u,rfl,rfl⟩ := hy
  obtain ⟨v,rfl,hv⟩ := hw
  have e (i : K) : C.π (f.val.val (C.z i*u)) = C.π (f.val.val u) :=
    hx _ _ (by simpa [C.kill] using edge f (C.z i*u)) (edge f u)
  choose g hg using fun i => C.lift (e i).symm
  have hi : Injective g := by
    intro i j h
    exact C.inj (mul_right_cancel (f.val.property.1 (by rw [← hg,← hg,h])))
  obtain ⟨k,hk⟩ := C.lift hv.symm
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hi k
  have a := f.val.property.1 ((hg i).symm.trans hk)
  rw [← a,map_mul,C.kill,one_mul]

variable [Finite G]
theorem manyClasses [Finite I] (C : Cover p G Q) (B : Classes S I)
    (m : ℕ) (h : m ≤ Nat.card I) : p^m ∣ Nat.card (Layer C S) := by
  let L : Labels p S (I → K) :=
    ⟨fun u x => u (B.r x),fun u y => -u (B.c y),fun _ _ => 0,
     fun _ _ _ => rfl, fun u v y => by simp [add_comm],fun u x y e => by simp [B.same x y e]⟩
  by_cases hn : Nonempty (Layer C S)
  · obtain ⟨f⟩ := hn
    have hd := labelCount L C (by
      intro u he
      funext i
      obtain ⟨x,rfl⟩ := B.onto i
      obtain ⟨y,hy⟩ := hasRow f x
      exact (he x y hy).1 (L.ok u x y hy))
    rw [Nat.card_fun,Nat.card_zmod] at hd
    exact dvd_trans (pow_dvd_pow p h) hd
  · let _ := not_nonempty_iff.mp hn
    simp

variable [Finite Q]
theorem pureNine (f : Layer C S) (h : ¬Few S) : p^9 ∣ Nat.card (Layer C S) := by
  classical
  let I := {x // Pure S x}
  have hi : 9 ≤ Nat.card I := Nat.le_of_not_gt h
  have hn : Nonempty I := Nat.card_pos_iff.mp (by omega : 0 < Nat.card I) |>.1
  let r (x : Q) : I := if e : Pure S x then ⟨x,e⟩ else hn.some
  obtain ⟨b⟩ := rowClass f r (by rintro ⟨x,hx⟩; exact ⟨x,by simp [r,hx]⟩) (by
    intro x w y a b
    by_cases e : Pure S x
    · rw [pureUnique f e a b]
    by_cases d : Pure S w
    · rw [pureUnique f d b a]
    simp [r,e,d])
  exact manyClasses C b 9 hi

theorem onMixed (hp : 3 ≤ p) (n : Nat.card Q = p^3) (f : Layer C S) (few : Few S)
    (t : Q → K) (h : ∀ x y, S x y → ¬Pure S x → t (x*y) = 0)
    (law : ∀ x y, t (x*y) = t x + t y - t 1) : ∀ z, t z = 0 := by
  classical
  have small : Nat.card {z // t z ≠ 0} < 9 := by
    have lift (z : {z // t z ≠ 0}) : ∃ x y, S x y ∧ x*y = z.val := by
      obtain ⟨w,hw⟩ := C.onto z.val
      obtain ⟨u,hu⟩ := Finite.surjective_of_injective f.val.property.2 w
      exact ⟨_,_,edge f u,by rw [← map_mul,show u * f.val.val u = w from hu, hw]⟩
    choose x y a b using lift
    let g : {z // t z ≠ 0} → {x // Pure S x} := fun z =>
      ⟨x z,by by_contra hn; exact z.property ((congrArg t (b z).symm).trans (h _ _ (a z) hn))⟩
    apply lt_of_le_of_lt _ few
    apply Nat.card_le_card_of_injective g
    intro u v e
    have e' : x u = x v := congrArg Subtype.val e
    have a' := a u
    rw [e'] at a'
    apply Subtype.ext
    rw [← b u,← b v,e',(g v).property _ _ a' (a v)]
  intro z
  by_contra hz
  have many : 27 ≤ Nat.card Q := by rw [n]; exact Nat.pow_le_pow_left hp 3
  by_cases h1 : ∃ a, t a ≠ t 1
  · obtain ⟨a,ha⟩ := h1
    let J := {z // t z ≠ 0}
    let g (x : Q) : Bool × J := if e : t x = 0 then
      (true,⟨a*x,by rw [law,e,add_zero]; exact sub_ne_zero.mpr ha⟩) else (false,⟨x,e⟩)
    have hi : Injective g := by
      intro x y he
      unfold g at he
      split at he <;> split at he <;> simp at he
      · exact mul_left_cancel (congrArg Subtype.val he)
      · exact congrArg Subtype.val he
    have k := Nat.card_le_card_of_injective g hi
    rw [Nat.card_prod,show Nat.card Bool=2 by simp] at k
    change Nat.card J < 9 at small
    omega
  · push Not at h1
    have k := Nat.card_le_card_of_injective
      (fun x => (⟨x,by rw [h1 x,← h1 z]; exact hz⟩ : {x // t x ≠ 0}))
      (fun _ _ e => congrArg Subtype.val e)
    omega

theorem extra [AddCommGroup A] [Finite A] [Finite I]
    (hp : 3 ≤ p) (n : Nat.card Q = p^3) (f : Layer C S) (few : Few S)
    (D : Characters p Q A) (B : Classes S I) (d m : ℕ)
    (hd : Nat.card A = p^d) (hm : m ≤ Nat.card I) :
    p^(1+d+m) ∣ Nat.card (Layer C S) := by
  let L : Labels p S (K × A × (I → K)) :=
    ⟨fun a x => a.1 + D.ev a.2.1 x + a.2.2 (B.r x),
     fun a y => D.ev a.2.1 y - a.2.2 (B.c y),fun a z => a.1 + D.ev a.2.1 z,
     fun a b x => by simp [D.sum]; abel, fun a b y => by simp [D.sum]; abel,
     fun a x y e => by simp [D.prod,B.same _ _ e]; abel⟩
  have h := labelCount L C (by
    rintro ⟨a,b,u⟩ q
    have ht : ∀ z, a+D.ev b z=0 := by
      apply onMixed hp n f few
      · intro x y e hn
        obtain ⟨r,c⟩ := (q x y e).2 hn
        exact (L.ok (a,b,u) x y e).symm.trans (by rw [r,c,add_zero])
      · intro x y; simp [D.prod]; abel
    have ha : a = 0 := by simpa using ht 1
    subst a
    have hb := D.sep b (by simpa using ht)
    subst b
    have hu : u = 0 := by
      funext i
      obtain ⟨x,rfl⟩ := B.onto i
      obtain ⟨y,e⟩ := hasRow f x
      have r := (q x y e).1 ((L.ok (0,0,u) x y e).trans (ht _))
      simpa [L] using r
    rw [hu]; rfl)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,hd,Nat.card_zmod,← pow_add,← pow_succ'] at h
  exact dvd_trans (pow_dvd_pow p (by omega)) h

end
end GraphMatroidApex
