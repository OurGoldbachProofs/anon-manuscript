import GraphMatroidUltimateCore.SingSpread

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

namespace Vertical
variable (D : Vertical (ZMod p))

theorem spread (hp : 5 ≤ p) (h : D.Valid) (f : FlatMap p) (hf : D.Holds f) :
    spreadPattern (pattern f) := by
  let R := pattern f
  have sm {x y : V K} (e : R x y) :
      R (loc 0 (1,0) x) (loc 0 (D.d,0) y) := flatStep hp hf.1 e
  have lg {x y : V K} (e : R x y) :
      R (loc 1 (0,0) x) (loc 1 (D.g,D.b) y) := flatStep hp hf.2 e
  have rr (x : V K) : ∃ y, R x y := ⟨_,0,rfl⟩
  have H (i : K) (y : V K) : ∃ x, x.2=i ∧ R x y := by
    apply verticalRange D.d D.g D.b h.1 h.2.2 (fun z => ∃ x, x.2=i ∧ R x z)
    · obtain ⟨t,ht⟩ := rr (0,i)
      exact ⟨t,(0,i),rfl,ht⟩
    · rintro _ ⟨x,rfl,e⟩
      exact ⟨loc 0 (1,0) x,by simp [loc,skew],sm e⟩
    · rintro _ ⟨x,rfl,e⟩
      exact ⟨loc 1 (0,0) x,by simp [loc,skew],lg e⟩
  have J (i : K) (z : V K) : ∃ x, x.2=i ∧ R x (z-x) := by
    apply verticalRange (1+D.d) D.g D.b h.2.1 h.2.2 (fun t => ∃ x, x.2=i ∧ R x (t-x))
    · obtain ⟨t,ht⟩ := rr (0,i)
      exact ⟨t+(0,i),(0,i),rfl,by simpa using ht⟩
    · rintro t ⟨x,rfl,e⟩
      refine ⟨loc 0 (1,0) x,by simp [loc,skew],?_⟩
      convert sm e using 1
      simp [loc,skew,Prod.ext_iff]
      ring
    · rintro t ⟨x,rfl,e⟩
      refine ⟨loc 1 (0,0) x,by simp [loc,skew],?_⟩
      convert lg e using 1
      simp [loc,skew,Prod.ext_iff]
      split_ands <;> ring
  intro d hd
  refine ⟨?_,?_,?_⟩
  · obtain ⟨y,hy⟩ := rr 0
    have hz : R 0 (loc 1 (D.g,D.b) y) := by
      have a := lg hy
      rwa [show loc (1:K) (0,0) 0 = 0 by ext <;> simp [loc,skew]] at a
    rcases verticalDot d (D.g,D.b) hd y _ (show y.2 ≠ (loc 1 (D.g,D.b) y).2 by
      simpa [loc,skew,eq_comm] using h.2.2) with a|a
    · exact ⟨_,_,_,hy,hz,a⟩
    · exact ⟨_,_,_,lg hy,lg hz,a⟩
  · obtain ⟨x,hx,hx'⟩ := H 0 0
    obtain ⟨y,hy,hy'⟩ := H 1 0
    rcases verticalDot d (0,0) hd x y (by rw [hx,hy]; exact zero_ne_one) with a|a
    · exact ⟨_,_,_,hx',hy',a⟩
    · exact ⟨_,_,_,lg hx',lg hy',a⟩
  · obtain ⟨x,hx,hx'⟩ := J 0 0
    obtain ⟨y,hy,hy'⟩ := J 1 0
    rcases verticalDot d (0,0) hd x y (by rw [hx,hy]; exact zero_ne_one) with a|a
    · exact ⟨0,_,_,hx',hy',a⟩
    have e (x : V K) : (D.g,D.b)-loc 1 (0,0) x = loc 1 (D.g,D.b) (0-x) := by
      simp [loc,skew,Prod.ext_iff]
      split_ands <;> ring
    exact ⟨(D.g,D.b),_,_,by rw [e]; exact lg hx',by rw [e]; exact lg hy',a⟩

theorem fixedPower (h : D.Valid) : p^p ∣ Nat.card {f : FlatMap p // D.Holds f} := by
  let M : Moves (K → K) {f : FlatMap p // D.Holds f} := {
    act e f := ⟨D.turn f.val f.property e,D.turn_holds _ f.property e⟩
    unit f := ⟨0,Subtype.ext (Subtype.ext (funext fun x => by simp [turn,move]))⟩
    rebase a := ⟨Equiv.addLeft a,fun b f => Subtype.ext (Subtype.ext (funext fun x =>
      by simp [turn,moveAdd]))⟩ }
  have hm := M.free (by
    intro f a b e
    funext i
    have eq := congrArg (fun z : {f : FlatMap p // D.Holds f} =>
      z.val.val ((0,i),0)) e
    have q : D.move a ((0,i),0) = D.move b ((0,i),0) := f.val.property.1 eq
    exact mul_left_cancel₀ h.2.1 (add_left_cancel (congrArg Prod.fst (congrArg Prod.fst q))))
  simpa [Nat.card_fun,Nat.card_zmod] using hm

end Vertical
end
end GraphMatroidUltimate
