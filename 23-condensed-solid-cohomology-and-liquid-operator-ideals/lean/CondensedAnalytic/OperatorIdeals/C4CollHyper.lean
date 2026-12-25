import CondensedAnalytic.OperatorIdeals.C4GeomSlice
import CondensedAnalytic.OperatorIdeals.C4CollSpaces
import CondensedAnalytic.OperatorIdeals.C3Spectral

/-! A hyperplane meeting few representatives, and the induced bounds
on every tangent slice whose base point belongs to that hyperplane. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Further
open Finset Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}
    [Fintype E] [DecidableEq E]

lemma representative_cut (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) (l : C3.Lines B R) {v : E} (hv : v ≠ 0) :
    (univ.filter (fun x : ↥R => B v x.val = 0)).card ≤ 4*p^6 := by
  let S := R.filter fun x => B v x = 0
  have he : S ⊆ R := filter_subset ..
  have heq : (univ.filter (fun x : ↥R => B v x.val = 0)).card = S.card := by
    simp only [S,card_filter]
    exact sum_coe_sort R (fun x => if B v x = 0 then 1 else 0)
  let W := B.orthogonal (Submodule.span (ZMod p) {v})
  have hm : ∀ x ∈ S, x ∈ W := fun _ hx =>
    (C3.Quad.ortho_mem _ _).mpr (mem_filter.mp hx).2
  have hw : finrank (ZMod p) W = 7+1 := by
    unfold W
    rw [LinearMap.BilinForm.finrank_orthogonal hb,hd,finrank_span_singleton hv]
  have hc := Geometry.scale_count (fun _ hx => l.valid _ (he hx))
    (fun _ hx _ hy => l.unique _ (he hx) _ (he hy)) hm
  rw [heq]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p-1)
  refine hc.trans ((large_iso_count hp hs hb hd (by decide) hw).trans ?_)
  calc
    _ = p^6*(2*p) := by ring
    _ ≤ p^6*(4*(p-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma tangent_cut (hp : 3 ≤ p) (hs : B.IsSymm) {x v : E} (s : Slice B x)
    (hx : B x x = 0) (hv : B v v ≠ 0) (h : B v x = 0) :
    ((C3.cone (B.restrict s.T)).filter fun y => B v y.val = 0).card ≤ 2*p^5 := by
  obtain ⟨u,c,he⟩ := (s.reduce v h).exists
  have hu : u ≠ 0 := by
    rintro rfl
    apply hv
    simp [he,hx]
  let W := (B.restrict s.T).orthogonal (Submodule.span (ZMod p) {u})
  have hw : finrank (ZMod p) W = 5+1 := by
    unfold W
    rw [LinearMap.BilinForm.finrank_orthogonal s.nondeg,s.rank,finrank_span_singleton hu]
  let Z := univ.filter fun y : W => B.restrict s.T y y = 0
  have hz : Z.card ≤ 2*p^5 :=
    Geometry.large_iso_count hp (hs.restrict _) s.nondeg s.rank (by decide) hw
  refine le_trans ?_ ((card_image_le (s := Z) (f := fun y : W => y.val)).trans hz)
  apply card_le_card
  intro y hy
  obtain ⟨hy,hh⟩ := mem_filter.mp hy
  have hm : y ∈ W := (C3.Quad.ortho_mem _ _).mpr ((s.read hs he y).symm.trans hh)
  exact mem_image.mpr ⟨⟨y,hm⟩,mem_filter.mpr ⟨mem_univ _,((C3.mem_cone _).mp hy).2⟩,rfl⟩

theorem hyper (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) (l : C3.Lines B R) (s : ∀ x : ↥R, Slice B x.val) :
    ∃ H : E →ₗ[ZMod p] ZMod p,
      (univ.filter (fun x : ↥R => H x.val = 0)).card ≤ 4*p^6 ∧
      ∀ x : ↥R, H x.val = 0 →
        ((C3.cone (B.restrict (s x).T)).filter (fun y => H y.val = 0)).card ≤ 2*p^5 := by
  have hn : ¬ Geometry.Totally B ⊤ := by
    intro ht
    have h := totally_rank hb hd ht
    rw [finrank_top,hd] at h
    omega
  obtain ⟨v,hv⟩ := Geometry.anisotropic_direction hp hs hn
  have he : v.val ≠ 0 := LinearMap.BilinForm.ne_zero_of_not_isOrtho_self v.val hv
  exact ⟨B v.val,representative_cut hp hs hb hd l he,
    fun x hx => tangent_cut hp hs (s x) (l.valid _ x.property).2 hv hx⟩

end CondensedAnalytic.OperatorIdeals.Further
