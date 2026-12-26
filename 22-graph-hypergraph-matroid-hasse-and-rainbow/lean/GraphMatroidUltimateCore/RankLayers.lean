import GraphMatroidUltimateCore.RankOrder

namespace GraphMatroidUltimate
open GraphMatroidApex Function Subgroup
noncomputable section

variable {G Q I : Type*} [CommGroup G] [CommGroup Q] {p : ℕ} [Fact p.Prime]
    {C : Cover p G Q} {S : Support Q} {L : ℕ}
local notation "K" => ZMod p

theorem rankOrbitRow [Finite Q] (f : Layer C S) (u : Q) (hu : orderOf u = p)
    (period : ∀ x y, S x y → S x (y*u)) (x y w : Q) (a : S x y) (b : S x w) :
    ∃ i : ℕ, y*u^i = w := by
  have h (i : ℕ) : S x (y*u^i) := by
    induction i with
    | zero => simpa using a
    | succ i ih => rw [pow_succ,← mul_assoc]; exact period _ _ ih
  let m (i : Fin p) : {w // S x w} := ⟨_,h i⟩
  have inj : Injective m := by
    intro i j e
    have a' : y*u^i.val = y*u^j.val := congrArg Subtype.val e
    have d := pow_inj_mod.mp (mul_left_cancel a')
    rw [hu,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at d
    exact Fin.ext d
  obtain ⟨i,hi⟩ := (inj.bijective_of_nat_card_le (by simpa using thin f x)).surjective ⟨w,b⟩
  exact ⟨_,congrArg Subtype.val hi⟩

variable [Finite G]
theorem rankPairedClasses [CommGroup I] [Finite I] (f : Layer C S)
    (q : Q →* I) (hq : Surjective q) (r : Q → I)
    (hr : ∀ x y, S x y → r x = q y) (mixed : ∀ x, ¬Pure S x) :
    p^(Nat.card I + Nat.card I) ∣ Nat.card (Layer C S) := by
  let B : Labels p S ((I → K) × (I → K)) :=
    ⟨fun a x => a.1 (r x) + a.2 (q x * r x),fun a y => -a.1 (q y),
     fun a z => a.2 (q z),fun _ _ _ => by simp; abel,
     fun _ _ _ => by simp [add_comm], fun a x y h => by simp [hr x y h]⟩
  have d := labelCount B C (by
    rintro ⟨v,w⟩ h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨y,rfl⟩ := hq i
      obtain ⟨x,a⟩ := hasCol f y
      simpa [B] using ((h x y a).2 (mixed x)).2
    · obtain ⟨z,rfl⟩ := hq i
      obtain ⟨s,rfl⟩ := C.onto z
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective f.val.property.2 s
      change x * f.val.val x = s at hx
      subst s
      obtain ⟨hr',hc'⟩ := (h _ _ (edge f x)).2 (mixed _)
      have t := B.ok (v,w) _ _ (edge f x)
      rw [hr',hc',add_zero] at t
      rw [map_mul]
      exact t.symm)
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_zmod,pow_add] using d

variable [Finite Q]

theorem rankPeriod (f : Layer C S) (u : Q) (hu : orderOf u = p)
    (period : ∀ x y, S x y → S x (y*u)) (size : L * p ≤ 2 * Nat.card Q) :
    p^L ∣ Nat.card (Layer C S) := by
  let J := zpowers u
  let q := QuotientGroup.mk' J
  choose c hc using hasRow f
  have nq := J.card_eq_card_quotient_mul_card_subgroup
  rw [show Nat.card J = p from (Nat.card_zpowers u).trans hu] at nq
  have bound : L ≤ Nat.card (Q ⧸ J) + Nat.card (Q ⧸ J) := by
    apply le_of_mul_le_mul_right _ (NeZero.pos p)
    rw [add_mul,← nq]
    omega
  refine dvd_trans (pow_dvd_pow p bound)
    (rankPairedClasses f q (QuotientGroup.mk'_surjective _) (fun x => q (c x)) ?_ ?_)
  · intro x y h
    obtain ⟨i,rfl⟩ := rankOrbitRow f u hu period x _ _ (hc x) h
    have e : q u = 1 := (QuotientGroup.eq_one_iff u).mpr (mem_zpowers _)
    rw [map_mul,map_pow,e,one_pow,mul_one]
  · intro x h
    have e : 1 = u := mul_left_cancel ((mul_one (c x)).trans
      (h _ _ (hc x) (period _ _ (hc x))))
    rw [← e,orderOf_one] at hu
    exact (Fact.out : p.Prime).ne_one hu.symm

theorem rankManyPure (f : Layer C S) (size : 2 * L ≤ Nat.card Q)
    (d : Q → Q) (inj : Injective d) (h : ∀ x, Pure S x ∨ Pure S (d x)) :
    p^L ∣ Nat.card (Layer C S) := by
  classical
  let I := {x // Pure S x}
  let g (x : Q) : Bool × I := if e : Pure S x then (true,⟨x,e⟩)
    else (false,⟨d x,(h x).resolve_left e⟩)
  have hi : Injective g := by
    intro x y e
    unfold g at e
    split at e <;> split at e <;> simp at e
    · exact congrArg Subtype.val e
    · exact inj (congrArg Subtype.val e)
  have card := size.trans (Nat.card_le_card_of_injective g hi)
  rw [Nat.card_prod,show Nat.card Bool = 2 by simp] at card
  have hn : Nonempty I := ⟨(g 1).2⟩
  let r (x : Q) : I := if e : Pure S x then ⟨x,e⟩ else hn.some
  obtain ⟨B⟩ := rowClass f r (by rintro ⟨x,hx⟩; exact ⟨x,by simp [r,hx]⟩) (by
    intro x w y a b
    by_cases e : Pure S x
    · rw [pureUnique f e a b]
    by_cases e' : Pure S w
    · rw [pureUnique f e' b a]
    simp [r,e,e'])
  exact manyClasses C B L (by omega)

end
end GraphMatroidUltimate
