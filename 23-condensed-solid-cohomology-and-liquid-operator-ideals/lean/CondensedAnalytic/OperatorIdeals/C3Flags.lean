import CondensedAnalytic.OperatorIdeals.C3Lines
import CondensedAnalytic.OperatorIdeals.C3Classes

/-! A family of distinct flags inducing the same equality pattern. -/
noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.C3
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}

theorem Lines.pencil (l : Lines B R) (hs : B.IsSymm) {x : E} (hx : x ∈ R)
    (W : Slice B x) (y : W.T) (hy : y ≠ 0) (hy' : B y.val y.val = 0) :
    ∃ (r : ZMod p → ↥R) (a : ZMod p → ZMod p), Function.Injective r ∧
      ∀ c, a c ≠ 0 ∧ x + c • y.val = a c • (r c).val ∧ B y.val (r c).val = 0 ∧
        ∀ t : ZMod p, y.val ≠ t • (r c).val := by
  obtain ⟨hx',hxx⟩ := l.valid _ hx
  have hh (c : ZMod p) : ∃ z : ↥R, ∃ b : ZMod p, b ≠ 0 ∧ x + c • y.val = b • z.val := by
    have hn : x + c • y.val ≠ 0 := by
      intro he
      exact one_ne_zero (W.no_multiple hx' y hy 1 c (by simpa using he)).1
    obtain ⟨z,hz,b,hb⟩ := l.full _ hn (by simp [hs.eq x y.val,W.ortho y,hy',hxx])
    exact ⟨⟨z,hz⟩,b,fun he => hn (by rw [hb,he,zero_smul]),hb⟩
  choose r a ha ha' using hh
  refine ⟨r,a,?_,fun c => ⟨ha c,ha' c,?_,?_⟩⟩
  · intro c d he
    have hm : a d • (x + c • y.val) = a c • (x + d • y.val) := by
      rw [ha' c,ha' d,he,smul_comm]
    have hv := W.no_multiple hx' y hy (a d - a c) (a d * c - a c * d) (by
      rw [sub_smul,sub_smul,mul_smul,mul_smul]
      rw [smul_add,smul_add] at hm
      exact (by linear_combination (norm := abel) hm))
    have hv' := sub_eq_zero.mp hv.2
    rw [sub_eq_zero.mp hv.1] at hv'
    exact mul_left_cancel₀ (ha c) hv'
  · have hb := congrArg (B y.val) (ha' c)
    simp only [map_add,map_smul,smul_eq_mul,W.ortho y,hy',mul_zero,zero_add] at hb
    exact (mul_eq_zero.mp hb.symm).resolve_left (ha c)
  intro t ht
  have he : t • (x + c • y.val) = a c • y.val := by
    rw [ha' c,ht,smul_comm]
  have hj := W.no_multiple hx' y hy t (t*c-a c) (by
    rw [sub_smul,mul_smul,← add_sub_assoc,← smul_add,he,sub_self])
  exact ha c (by simpa [hj.1] using hj.2)

theorem Slice.rotate {x : E} (V : Slice B x) (hs : B.IsSymm) (hx : B x x = 0)
    {y : E} (hy : B y y = 0) (h1 : B y x = 0) (h2 : ∀ t : ZMod p, y ≠ t • x) :
    ∃ z : V.T, z ≠ 0 ∧ B z.val z.val = 0 ∧ ∃ t : ZMod p, y = z.val + t • x := by
  obtain ⟨z,⟨t,ht⟩,_⟩ := V.reduce y h1
  refine ⟨z,?_,?_,t,ht⟩
  · rintro rfl
    exact h2 t (by simpa using ht)
  rw [ht] at hy
  simpa [hx,V.ortho z,hs.eq x z.val] using hy

lemma skew_read {A : E →ₗ[ZMod p] E} (hA : ∀ x, B (A x) x = 0)
    {x y r z : E} {a c t : ZMod p}
    (h₁ : x + c • y = a • r) (h₂ : y = z + t • r) (d : ZMod p) :
    a * B (A r) (d • z) = d * B (A x) y := by
  have h : B (A (a • r)) y = B (A x) y := by rw [← h₁]; simp [hA]
  conv_lhs at h => rw [h₂]
  simp only [map_smul,map_add,LinearMap.smul_apply,smul_eq_mul,hA,mul_zero,add_zero] at h
  rw [map_smul,smul_eq_mul,mul_left_comm,h]

variable {ι : Type} [Fintype E] [DecidableEq E]

def look (A : ι → E →ₗ[ZMod p] E) (s : ∀ x : ↥R, Slice B x.val)
    (v : ∀ x : ↥R, Fin (p^4-1) ≃ ↥(cone (B.restrict (s x).T)))
    (q : ↥R × Fin (p^4-1)) (i : ι) : ZMod p :=
  B (A i q.1.val) (v q.1 q.2).val.val

theorem duplicates (l : Lines B R) (hs : B.IsSymm)
    (A : ι → E →ₗ[ZMod p] E) (hA : ∀ i x, B (A i x) x = 0)
    (s : ∀ x : ↥R, Slice B x.val)
    (v : ∀ x : ↥R, Fin (p^4-1) ≃ ↥(cone (B.restrict (s x).T)))
    (q : ↥R × Fin (p^4-1)) :
    ∃ w : Fin (p*(p-1)) → ↥R × Fin (p^4-1), Function.Injective w ∧
      ∀ j, test p (look A s v) (w j) = test p (look A s v) q := by
  let y := (v q.1 q.2).val
  obtain ⟨hy,hy'⟩ := (mem_cone _).mp (v q.1 q.2).property
  obtain ⟨r,a,hr,ha⟩ := l.pencil hs q.1.property (s q.1) y hy hy'
  choose z hz hz' t ht using fun c => (s (r c)).rotate hs (l.valid _ (r c).property).2 hy'
    (ha c).2.2.1 (ha c).2.2.2
  let g (c : ZMod p) (d : (ZMod p)ˣ) : ↥(cone (B.restrict (s (r c)).T)) :=
    ⟨(d : ZMod p) • z c,(mem_cone _).mpr
      ⟨smul_ne_zero d.ne_zero (hz c),by
        change B ((d : ZMod p) • (z c).val) ((d : ZMod p) • (z c).val) = 0
        simp [hz' c]⟩⟩
  let w (z' : ZMod p × (ZMod p)ˣ) := (r z'.1,(v (r z'.1)).symm (g z'.1 z'.2))
  let e : Fin (p*(p-1)) ≃ ZMod p × (ZMod p)ˣ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_units,ZMod.card])).symm
  have hw : Function.Injective w := by
    rintro ⟨c,d⟩ ⟨c',d'⟩ he
    have he' : c = c' := hr (Prod.mk.inj he).1
    subst c'
    have hh : g c d = g c d' := (v (r c)).symm.injective (Prod.mk.inj he).2
    have hd : d = d' := Units.ext (smul_left_injective (ZMod p) (hz c) (congrArg Subtype.val hh))
    rw [hd]
  refine ⟨w ∘ e,hw.comp e.injective,fun j => ?_⟩
  rw [Function.comp_apply]
  generalize e j = k
  obtain ⟨c,d⟩ := k
  have he (i : ι) : a c * look A s v (w (c,d)) i = (d:ZMod p) * look A s v q i := by
    simp only [look,w,Equiv.apply_symm_apply]
    exact skew_read (hA i) (ha c).2.1 (ht c) d
  funext i h
  have hi : look A s v (w (c,d)) i = look A s v (w (c,d)) h ↔
      look A s v q i = look A s v q h := by
    rw [← mul_right_inj' (ha c).1,he,he,mul_right_inj' d.ne_zero]
  simp only [test,mark,hi]

end CondensedAnalytic.OperatorIdeals.C3
