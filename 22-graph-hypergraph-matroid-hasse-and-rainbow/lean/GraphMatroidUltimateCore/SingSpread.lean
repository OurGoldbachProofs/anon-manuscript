import GraphMatroidUltimateCore.SingData

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem verticalDot (d b : V K) (hd : d ≠ 0) (x y : V K) (hne : x.2 ≠ y.2) :
    dot d x ≠ dot d y ∨ dot d (loc 1 b x) ≠ dot d (loc 1 b y) := by
  by_contra! h
  simp [dot,loc,skew] at h
  have a := (mul_eq_zero.mp (show d.1*(x.2-y.2)=0 by
    linear_combination h.2 - h.1)).resolve_right (sub_ne_zero.mpr hne)
  have c := (mul_eq_zero.mp (show d.2*(x.2-y.2)=0 by
    rw [a] at h; linear_combination h.1)).resolve_right (sub_ne_zero.mpr hne)
  exact hd (Prod.ext a c)

theorem verticalRange (α g b : K) (ha : α ≠ 0) (hb : b ≠ 0) (S : V K → Prop)
    (h : ∃ x, S x) (ht : ∀ y, S y → S (loc 0 (α,0) y))
    (hl : ∀ y, S y → S (loc 1 (g,b) y)) (z : V K) : S z := by
  have row {x : V K} (hx : S x) (r : K) : S (r,x.2) := by
    have hh (n : ℕ) : S (x.1+n*α,x.2) := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        convert ht _ ih using 1
        simp [loc,skew]
        ring
    let t := (r-x.1)/α
    have a : x.1+t*α=r := by dsimp [t]; rw [div_mul_cancel₀ _ ha]; ring
    simpa only [ZMod.natCast_zmod_val,a] using hh t.val
  obtain ⟨x,hx⟩ := h
  have hh (n : ℕ) : S (z.1,x.2+n*b) := by
    induction n with
    | zero => simpa using row hx z.1
    | succ n ih =>
      convert row (hl _ ih) z.1 using 1
      simp [loc,skew]
      ring
  let t := (z.2-x.2)/b
  have a : x.2+t*b=z.2 := by dsimp [t]; rw [div_mul_cancel₀ _ hb]; ring
  simpa only [ZMod.natCast_zmod_val,a,Prod.mk.eta] using hh t.val

end
end GraphMatroidUltimate
