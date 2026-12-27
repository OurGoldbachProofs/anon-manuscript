import BrauerManinLifting.Surface

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Coupling
variable {I : Type} [Fintype I]

/-- The center is the only prime with a nonzero (2/p) bit.
The parameter a is the (-2/p) bit there. -/
def star (I : Type) [Fintype I] (a : ZMod 2) :
    Set ((Option I → ZMod 2) × (Option I → ZMod 2)) :=
  {w | (∀ i, w.1 (some i) - w.1 none = 0) ∧
    (∀ i, w.2 (some i) - w.2 none = 0) ∧
    (∑ i : I, (w.1 none - w.1 (some i))) + a*w.1 none + w.2 none = 0 ∧
    (∑ i : I, (w.2 none - w.2 (some i))) + w.1 none + w.2 none = 0}

theorem reduce (a : ZMod 2) (x y : Option I → ZMod 2) :
    (x,y) ∈ star I a ↔
      ∃ c : ZMod 2, (a-1)*c = 0 ∧ x = (fun _ => c) ∧ y = (fun _ => c) := by
  constructor
  · rintro ⟨hx,hy,u,v⟩
    have X : x = fun _ => x none := by
      funext i
      cases i with
      | none => rfl
      | some j => exact sub_eq_zero.mp (hx j)
    have Y : y = fun _ => y none := by
      funext i
      cases i with
      | none => rfl
      | some j => exact sub_eq_zero.mp (hy j)
    change (∑ i : I, (x none - x (some i))) + a*x none + y none = 0 at u
    change (∑ i : I, (y none - y (some i))) + x none + y none = 0 at v
    rw [X] at u
    rw [Y] at v
    simp only [sub_self,Finset.sum_const_zero,zero_add] at u v
    have e : y none = x none :=
      (show ∀ c d : ZMod 2, c+d = 0 → d = c by decide) _ _ v
    exact ⟨x none,by linear_combination u-v,X,Y.trans (by rw [e])⟩
  rintro ⟨c,h,rfl,rfl⟩
  have p := (show ∀ a c : ZMod 2, (a-1)*c = 0 → a*c+c = 0 ∧ c+c = 0 by decide) a c h
  simpa [star] using p

theorem counts (I : Type) [Fintype I] :
    Nat.card ↥(star I 0) = 1 ∧ Nat.card ↥(star I 1) = 2 := by
  have f (a : ZMod 2) :
      Nat.card ↥(star I a) = Nat.card {c : ZMod 2 // (a-1)*c = 0} := by
    let g : {c : ZMod 2 // (a-1)*c = 0} → ↥(star I a) :=
      fun c => ⟨(fun _ => c.val, fun _ => c.val),
        (reduce a _ _).mpr ⟨c,c.property,rfl,rfl⟩⟩
    have bij : Function.Bijective g := by
      constructor
      · exact fun _ _ h => Subtype.ext (congrArg (fun w : ↥(star I a) => w.val.1 none) h)
      rintro ⟨⟨x,y⟩,h⟩
      obtain ⟨c,hc,rfl,rfl⟩ := (reduce _ _ _).mp h
      exact ⟨⟨c,hc⟩,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective g bij)).symm
  rw [f,f,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide

/-- Extra mutually isolated primes congruent to one modulo eight each
supply two free bits, before any higher descent. -/
theorem isolated (I J : Type) [Fintype I] [Fintype J] (a : ZMod 2) :
    Nat.card (↥(star I a) × (J → ZMod 2 × ZMod 2)) =
      2 ^ (a.val + 2 * Fintype.card J) := by
  classical
  have aux : Nat.card ↥(star I a) = 2 ^ a.val := by
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl|rfl
    · simpa using (counts I).1
    rw [show (1 : ZMod 2).val = 1 from rfl,pow_one]; exact (counts I).2
  rw [Nat.card_prod,aux,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,
    ZMod.card,pow_add,pow_mul]
  rfl

/-- The same prime support indexes the obstruction and the two star kernels. -/
theorem simultaneous (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 1) :
    let m := ∏ p ∈ S, p
    Surface.tables m 0 1 (fun _ => 0) ∧
    (∀ a b f, Surface.tables m a b f → a+b+∑ p ∈ S, f p ≠ 0) ∧
    Nat.card ↥(star ↥S 0) = 1 ∧ Nat.card ↥(star ↥S 1) = 2 := by
  obtain ⟨w,t⟩ := Surface.all_k S h
  refine ⟨w,fun a b f g => ?_,counts ↥S⟩
  rw [t a b f g S (fun p hp => ⟨(h p hp).1,by have := (h p hp).2; omega⟩)]
  exact one_ne_zero

theorem ranks {r s t u : ℕ} (first : r + s = 0) (second : t + u = 1)
    (infinitePoint : 1 ≤ t) : r = 0 ∧ s = 0 ∧ t = 1 ∧ u = 0 := by omega

end Coupling

end BrauerManinLifting
