import CondensedAnalytic.OperatorIdeals.C4Shear

/-! From ordered vectors to a line and a nonzero null vector in its tangent quotient. -/
noncomputable section
open Finset CondensedAnalytic.OperatorIdeals.C3
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}

lemma frame_lift {x : E} (hx : x ≠ 0) (h₀ : B x x = 0)
    (s : Slice B x) (u : s.T) (hu : u ≠ 0) (ht : B u.val u.val = 0) :
    Frame B x u.val := by
  exact ⟨hx,h₀,s.ortho u,ht,fun _ he => hu (s.clear u he)⟩

lemma base_sum [Fintype E] (l : Lines B R) (f : E → ℝ)
    (hz : ∀ x, ¬(x ≠ 0 ∧ B x x = 0) → f x = 0)
    (hf : ∀ x (c : ZMod p), c ≠ 0 → f (c • x) = f x) :
    ∑ x, f x = ((p-1:ℕ):ℝ) * ∑ x : ↥R, f x.val := by
  let e (z : ↥R × (ZMod p)ˣ) := (z.2 : ZMod p) • z.1.val
  have hi : Function.Injective e := by
    rintro ⟨u,c⟩ ⟨v,d⟩ he
    change (c:ZMod p) • u.val = (d:ZMod p) • v.val at he
    have hu : v = u := Subtype.ext (l.unique _ u.property _ v.property
      ((d:ZMod p)⁻¹ * c) (by rw [mul_smul,he,inv_smul_smul₀ d.ne_zero]))
    subst v
    exact Prod.ext rfl (Units.ext (smul_left_injective (ZMod p) (l.valid _ u.property).1 he))
  have hh (x) (hx : x ∉ Set.range e) : f x = 0 := by
    apply hz
    rintro ⟨h₁,h₂⟩
    obtain ⟨y,hy,c,hc⟩ := l.full x h₁ h₂
    have hn : c ≠ 0 := fun he => h₁ (by rw [hc,he,zero_smul])
    exact hx ⟨(⟨y,hy⟩,Units.mk0 c hn),hc.symm⟩
  rw [← Fintype.sum_of_injective e hi (fun z => f z.1.val) f hh
    (fun z => (hf _ _ z.2.ne_zero).symm),Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_units,ZMod.card,nsmul_eq_mul,← mul_sum]

variable [Fintype E] [DecidableEq E]

lemma quotient_sum (hs : B.IsSymm) {x : E} (hx : x ≠ 0) (h₀ : B x x = 0) (s : Slice B x)
    (f : E → ℝ) (hz : ∀ y, ¬ Frame B x y → f y = 0)
    (hf : ∀ y (c : ZMod p), f (y+c • x) = f y) :
    ∑ y, f y = (p:ℝ) * ∑ v ∈ cone (B.restrict s.T), f v.val := by
  let C := cone (B.restrict s.T)
  let e (z : ↥C × ZMod p) := z.1.val.val + z.2 • x
  have hi : Function.Injective e := by
    rintro ⟨u,c⟩ ⟨v,d⟩ he
    change u.val.val + c • x = v.val.val + d • x at he
    have hh : u.val = v.val := (s.collision (a := u.val.val + c • x)
      (b := v.val.val + d • x) rfl rfl).mpr ⟨0,by simp [he]⟩
    have hu : u = v := Subtype.ext hh
    subst v
    exact Prod.ext rfl (smul_left_injective (ZMod p) hx (add_left_cancel he))
  have hs' (y : E) (hy : y ∉ Set.range e) : f y = 0 := by
    apply hz y
    intro h
    obtain ⟨v,⟨c,rfl⟩,_⟩ := s.reduce y h.2.2.1
    have ht : v ≠ 0 := fun he => h.2.2.2.2 c (by simp [he])
    have hh : B v.val v.val = 0 := by
      simpa [s.ortho v,hs.eq x v.val,h₀] using h.2.2.2.1
    exact hy ⟨(⟨v,(mem_cone _).mpr ⟨ht,hh⟩⟩,c),rfl⟩
  have hh := Fintype.sum_of_injective e hi (fun z => f z.1.val.val) f hs'
    (fun z => (hf z.1.val.val z.2).symm)
  rw [← hh,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum]
  rw [sum_coe_sort C (fun v => f v.val)]

lemma flags_sum (hs : B.IsSymm) (l : Lines B R) (s : ∀ x : ↥R, Slice B x.val)
    (F : E → E → ℝ) (hz : ∀ x y, ¬ Frame B x y → F x y = 0)
    (hf : ∀ x y (c : ZMod p), c ≠ 0 → F (c • x) y = F x y)
    (ht : ∀ x y (c : ZMod p), F x (y+c • x) = F x y) :
    ∑ x, ∑ y, F x y = ((p-1:ℕ):ℝ)*p *
      ∑ x : ↥R, ∑ v ∈ cone (B.restrict (s x).T), F x.val v.val := by
  rw [base_sum l (fun x => ∑ y, F x y)
    (fun x hx => sum_eq_zero fun y _ => hz _ _ (fun he => hx ⟨he.1,he.2.1⟩))
    (fun x c hc => sum_congr rfl fun y _ => hf x y c hc),mul_assoc _ (p:ℝ)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  exact quotient_sum hs (l.valid _ x.property).1 (l.valid _ x.property).2 (s x) _ (hz _) (ht _)

def marks (B : LinearMap.BilinForm (ZMod p) E) (A D : E →ₗ[ZMod p] E) (x y : E) :=
  mark p (B (A x) y) (B (D x) y)

lemma weighted_flags (hp : 3 ≤ p) (hs : B.IsSymm) (l : Lines B R)
    (s : ∀ x : ↥R, Slice B x.val) (A D : E →ₗ[ZMod p] E)
    (ha : ∀ x y, B (A x) y = -B (A y) x) (hd : ∀ x y, B (D x) y = -B (D y) x)
    (H : E →ₗ[ZMod p] ZMod p) :
    (∑ x : ↥R, ∑ y ∈ cone (B.restrict (s x).T), marks B A D x.val y.val) =
      ∑ x : ↥R, ∑ y ∈ cone (B.restrict (s x).T), discount H x.val y.val * marks B A D x.val y.val := by
  have h₀ (T : E →ₗ[ZMod p] E) (ht : ∀ x y, B (T x) y = -B (T y) x) (x) : B (T x) x = 0 :=
    (mul_eq_zero.mp (show 2*B (T x) x = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (ht x x))).resolve_left (char_ne_two hp)
  let F := gated B A D
  have hz (x y) (h : ¬ Frame B x y) : F x y = 0 := ite_eq_right h
  have hf (x y) (c : ZMod p) (hc : c ≠ 0) : F (c • x) y = F x y := gated_scale A D x y hc
  have ht := gated_shear hs (h₀ _ ha) (h₀ _ hd)
  have he := hyperplane_sum H F (gated_symm hs ha hd) ht
  have hfs (x y) (c : ZMod p) (hc : c ≠ 0) :
      discount H (c • x) y * F (c • x) y = discount H x y * F x y := by
    simp [discount,hf _ _ _ hc,hc]
  have hts (x y) (c : ZMod p) :
      discount H x (y+c • x) * F x (y+c • x) = discount H x y * F x y := by
    unfold F
    rw [ht]
    by_cases hx : H x = 0 <;> simp [discount,hx]
  rw [flags_sum hs l s F hz hf ht,
    flags_sum hs l s _ (fun x y h => by rw [hz x y h,mul_zero]) hfs hts] at he
  have hp' : 0 < p-1 := by omega
  have hpp : 0 < p := by omega
  have hu := mul_left_cancel₀ (show ((p-1:ℕ):ℝ)*p ≠ 0 by positivity) he
  have hv (x : ↥R) (y : (s x).T) (hy : y ∈ cone (B.restrict (s x).T)) :
      F x.val y.val = marks B A D x.val y.val := by
    have ha' := l.valid _ x.property
    obtain ⟨hy₁,hy₂⟩ := (mem_cone _).mp hy
    exact ite_eq_left (frame_lift ha'.1 ha'.2 _ y hy₁ hy₂)
  exact (sum_congr rfl (fun x _ => sum_congr rfl (fun y hy => (hv x y hy).symm))).trans
    (hu.trans (sum_congr rfl fun x _ => sum_congr rfl fun y hy => by rw [hv x y hy]))

end CondensedAnalytic.OperatorIdeals.Further
