import AlgebraicLifting.HStarV7.Piece

/-! A family of simplicial cones with common faces stays such a family after
stellar insertion. Positivity on at least one marked ray is preserved. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

open scoped Classical

variable {β γ ι : Type} [Fintype β] [Fintype γ] [Fintype ι]
    {F : Frame β ι} {G : Frame γ ι} {v : ι → ℤ} {p : Space ι}

namespace Piece

theorem compare (a : Piece F v) (b : Piece G v) (hp : 0 ≤ a.frame.coord p)
    (hq : 0 ≤ b.frame.coord p) (hs : shares F G p) : a.scale p ≤ b.scale p := by
  rcases (a.nonneg hp).eq_or_lt with ht|ht
  · exact ht ▸ b.nonneg hq
  have he (i) := show 0 ≤ F.coord (p - a.scale p • vertex v) i from a.residual hp i
  simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonneg] at he
  have hz := a.affected ht
  have hg := carry hz (show shares F G (vertex v) from fun i hi =>
    hs _ ((mul_pos ht hi).trans_le (he i)))
  have hr := carry (a.residual hp) (show shares F G (p - a.scale p • vertex v) by
    intro i hi
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_pos] at hi
    exact hs _ (lt_of_le_of_lt (mul_nonneg ht.le (hz i)) hi))
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp
    (show b.val ≠ none from fun h => b.property.2 h hg)
  have h := (b.new (p := p) _ hj).2.2
  have h' := show 0 ≤ G.coord (p - a.scale p • vertex v) j from hr j
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonneg] at h'
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at h
  exact le_of_mul_le_mul_right (h'.trans_eq h) (b.property.1 _ hj).2

theorem common (a : Piece F v) (b : Piece G v) (hp : 0 ≤ a.frame.coord p)
    (hq : 0 ≤ b.frame.coord p)
    (hs : ∀ x, 0 ≤ F.coord x → 0 ≤ G.coord x → shares F G x)
    (hr : shares G F p) : shares a.frame b.frame p := by
  have he := le_antisymm (a.compare b hp hq (hs p (a.parent hp) (b.parent hq)))
    (b.compare a hq hp hr)
  intro i hi
  by_cases hi' : a.val = some i
  · obtain ⟨h₁,h₂,_⟩ := a.new (p := p) i hi'
    have ht := (hi.trans_eq h₂).trans_eq he
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (show b.val ≠ none from fun h => by
      simp [scale,h] at ht)
    exact ⟨j,h₁.trans (b.new (p := p) j hj).1.symm⟩
  have h₀ := b.residual hq
  rw [←he] at h₀
  obtain ⟨j,hj,hj'⟩ := transfer h₀ (show shares G F (p - a.scale p • vertex v) by
    have hp' := a.residual hp
    intro l hl
    have hs' := hs _ hp' h₀
    obtain ⟨k,hk,_⟩ := transfer hp' hs' hl
    exact ⟨k,hk.symm⟩) (hi.trans_eq (a.old _ hi').2)
  have hn : b.val ≠ some j := by
    intro h
    have hz := (b.new (p := p) j h).2.2
    rw [←he,hj',←(a.old _ hi').2] at hz
    exact hi.ne' hz
  exact ⟨j,((a.old (p := p) _ hi').1.trans hj.symm).trans (b.old (p := p) _ hn).1.symm⟩

theorem disjoint (a b : Piece F v)
    (ha : ∀ i, 0 < a.frame.coord p i) (hb : ∀ i, 0 < b.frame.coord p i) : a = b := by
  have hp : 0 ≤ a.frame.coord p := fun i => (ha i).le
  have hq : 0 ≤ b.frame.coord p := fun i => (hb i).le
  have hs : shares F F p := fun i _ => ⟨i,rfl⟩
  have he := le_antisymm (a.compare b hp hq hs) (b.compare a hq hp hs)
  apply Subtype.ext
  by_cases h : 0 ≤ F.coord (vertex v)
  · obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp
      (show b.val ≠ none from fun e => b.property.2 e h)
    rw [hj]
    by_contra hn
    have hz := (b.new (p := p) j hj).2.2
    rw [←he,←(a.old _ hn).2] at hz
    exact (ha j).ne' hz
  have none (c : Piece F v) : c.val = none :=
    Option.eq_none_iff_forall_not_mem.mpr fun i hi => h (c.property.1 _ hi).1
  exact (none a).trans (none b).symm

theorem cover (v : ι → ℤ) (hp : 0 ≤ F.coord p) : ∃ a : Piece F v, 0 ≤ a.frame.coord p := by
  by_cases h : 0 ≤ F.coord (vertex v)
  · let z := F.coord (vertex v)
    have hn : (posRays z).Nonempty := by
      by_contra h'
      have h'' : ∑ i, F.coord (vertex v) i ≤ 0 := sum_nonpos fun i _ =>
        not_lt.mp fun hi => h' ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      rw [F.height] at h''
      exact one_pos.not_ge h''
    obtain ⟨i,hi,hmin⟩ := exists_min_image (posRays z) (fun j => F.coord p j / z j) hn
    refine ⟨cut h ⟨i,hi⟩,?_⟩
    rw [frame_cut]
    intro j
    change 0 ≤ if j = i then F.coord p j / z j else F.coord p j - F.coord p i / z i * z j
    split
    · exact div_nonneg (hp j) (h j)
    apply sub_nonneg.mpr
    rcases (show 0 ≤ z j from h j).eq_or_lt with hj | hj
    · rw [←hj,mul_zero]
      exact hp j
    exact (le_div_iff₀ hj).mp (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact ⟨stay h,by rw [frame_stay]; exact hp⟩

end Piece

structure Mesh (A : (β → ℝ) →ₗ[ℝ] Space ι) (M : (ι → ℤ) → Prop) where
  X : Type
  [fin : Fintype X]
  J : X → Type
  [finJ : ∀ x, Fintype (J x)]
  F : ∀ x, Frame (J x) ι
  cover : ∀ p ∈ interior (cone A), 0 < p.1 → ∃ x, 0 ≤ (F x).coord p
  inside : ∀ x p, 0 ≤ (F x).coord p → p ∈ cone A
  strict : ∀ x y p, (∀ i, 0 < (F x).coord p i) → (∀ i, 0 < (F y).coord p i) → x = y
  common : ∀ x y p, 0 ≤ (F x).coord p → 0 ≤ (F y).coord p → shares (F x) (F y) p
  marked : ∀ x u, M u → 0 ≤ (F x).coord (vertex u) →
    ∃ i, M ((F x).vertices i) ∧ 0 < (F x).coord (vertex u) i

attribute [instance] Mesh.fin Mesh.finJ

namespace Mesh
variable {A : (β → ℝ) →ₗ[ℝ] Space ι} {M : (ι → ℤ) → Prop} (T : Mesh A M)
def refineAt (v : ι → ℤ) (hm : M v) : Mesh A M where
  X := Σ x, Piece (T.F x) v
  J x := T.J x.1
  F x := x.2.frame
  cover p hp hpos := by
    obtain ⟨x,hx⟩ := T.cover p hp hpos
    obtain ⟨a,ha⟩ := Piece.cover v hx
    exact ⟨⟨x,a⟩,ha⟩
  inside x p hp := T.inside x.1 _ (x.2.parent hp)
  strict := by
    rintro ⟨x,a⟩ ⟨y,b⟩ p ha hb
    obtain rfl := T.strict x y p (a.strict ha) (b.strict hb)
    rw [Piece.disjoint a b ha hb]
  common x y p hp hq := x.2.common y.2 hp hq (T.common _ _)
    (T.common _ _ _ (y.2.parent hq) (x.2.parent hp))
  marked := by
    rintro ⟨x,a⟩ u hu hp
    obtain ⟨j,hj,hj'⟩ := T.marked x u hu (a.parent hp)
    rcases (a.nonneg (p := vertex u) hp).eq_or_lt with ht|ht
    · have hn : a.val ≠ some j := by
        intro he
        have hz := (a.new (p := vertex u) j he).2.2
        rw [← ht,zero_smul,sub_zero] at hz
        exact hj'.ne' hz
      refine ⟨j,?_,?_⟩
      · change M (a.frame.vertices j)
        rw [(a.old (p := vertex u) j hn).1]
        exact hj
      change 0 < a.frame.coord (vertex u) j
      rw [(a.old _ hn).2,←ht,zero_smul,sub_zero]
      exact hj'
    obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp
      (show a.val ≠ none from fun e => by simp [Piece.scale,e] at ht)
    refine ⟨l,?_,?_⟩
    · exact (a.new (p := vertex u) _ hl).1.symm ▸ hm
    exact ht.trans_eq (a.new _ hl).2.1.symm

def unused (u : ι → ℤ) : Prop := ∀ x i, (T.F x).vertices i ≠ u

omit [Fintype β] in
theorem still_unused (hm : M v) {u : ι → ℤ} (hu : T.unused u) (hne : v ≠ u) :
    (T.refineAt v hm).unused u := by
  rintro ⟨x,a⟩ i
  change a.frame.vertices i ≠ u
  by_cases h : a.val = some i
  · rw [(a.new (p := 0) i h).1]
    exact hne
  rw [(a.old (p := 0) i h).1]
  exact hu _ _

end Mesh

end AlgebraicLifting.HStarV7
