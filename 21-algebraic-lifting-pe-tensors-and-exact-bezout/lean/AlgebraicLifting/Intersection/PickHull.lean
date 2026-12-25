import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Upper edges of a finite lattice hull

If a point lies strictly above the chord joining two fiber maxima,
a generator maximizing the signed height does too. Its projection
lies strictly between those of the endpoints.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Pick
open MeasureTheory Set

variable {V : Finset (ℤ × ℤ)} {P : Set (ℝ × ℝ)} {a b x y : ℝ}

def embed (z : ℤ × ℤ) : ℝ × ℝ := (z.1, z.2)

def latticeHull (V : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  convexHull ℝ (embed '' (V : Set (ℤ × ℤ)))

theorem compact_hull (V : Finset (ℤ × ℤ)) : IsCompact (latticeHull V) :=
  (V.finite_toSet.image embed).isCompact_convexHull ℝ

theorem convex_hull (V : Finset (ℤ × ℤ)) : Convex ℝ (latticeHull V) :=
  convex_convexHull _ _

theorem mem_hull {v : ℤ × ℤ} (hv : v ∈ V) : embed v ∈ latticeHull V :=
  subset_convexHull _ _ (mem_image_of_mem _ hv)

def upper (P : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup {y | (x,y) ∈ P}

theorem compact_fiber (hP : IsCompact P) (x : ℝ) : IsCompact {y | (x,y) ∈ P} := by
  have e : {y | (x,y) ∈ P} = Prod.snd '' (P ∩ Prod.fst ⁻¹' {x}) := by
    ext y
    constructor
    · exact fun hy => ⟨(x,y), ⟨hy, rfl⟩, rfl⟩
    · rintro ⟨⟨u,v⟩, ⟨h, rfl : u = x⟩, rfl⟩
      exact h
  rw [e]
  exact (hP.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem upper_mem (hP : IsCompact P) (hx : x ∈ Prod.fst '' P) : (x, upper P x) ∈ P := by
  rcases hx with ⟨⟨u,v⟩, hu, rfl⟩
  exact (compact_fiber hP u).sSup_mem ⟨v, hu⟩

theorem le_upper (hP : IsCompact P) (h : (x,y) ∈ P) : y ≤ upper P x :=
  le_csSup (compact_fiber hP x).bddAbove h

theorem fiber_mix (hP : Convex ℝ P) {u v s t : ℝ}
    (hu : (a,u) ∈ P) (hv : (b,v) ∈ P)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s*a + t*b, s*u + t*v) ∈ P := hP hu hv hs ht hst

theorem proj_Icc (hP : Convex ℝ P) (ha : a ∈ Prod.fst '' P)
    (hb : b ∈ Prod.fst '' P) : Icc a b ⊆ Prod.fst '' P :=
  (hP.linear_image (LinearMap.fst ℝ ℝ ℝ)).ordConnected.out ha hb

theorem chord_mem (hP : Convex ℝ P) {m c : ℝ}
    (ha : (a,m*a+c) ∈ P) (hb : (b,m*b+c) ∈ P)
    (hx : x ∈ Icc a b) : (x,m*x+c) ∈ P := by
  rw [← segment_eq_Icc (hx.1.trans hx.2)] at hx
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
  have e : s*(m*a+c) + t*(m*b+c) = m*(s*a+t*b)+c := by
    linarith only [congrArg (fun z => z * c) hst]
  exact e ▸ fiber_mix hP ha hb hs ht hst

theorem above_chord (hc : Convex ℝ P) (hk : IsCompact P) {m c : ℝ}
    (ha : (a,y) ∈ P) (hy : m*a+c < y) (hb : (b,m*b+c) ∈ P)
    (hx : x ∈ openSegment ℝ a b) : m*x+c < upper P x := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
  apply lt_of_lt_of_le _ (le_upper hk (fiber_mix hc ha hb hs.le ht.le hst))
  simp only [smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left hy hs, congrArg (fun z => z * c) hst]

theorem support_max (V : Finset (ℤ × ℤ)) (hn : V.Nonempty) (m : ℝ) :
    ∃ v ∈ V, ∀ z ∈ latticeHull V, z.2 - m*z.1 ≤ v.2 - m*v.1 := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - m • LinearMap.fst ℝ ℝ ℝ
  obtain ⟨v,hv,hle⟩ := V.exists_max_image (fun u => L (embed u)) hn
  refine ⟨v,hv,?_⟩
  have h : latticeHull V ⊆ {z | L z ≤ L (embed v)} := by
    refine convexHull_min ?_ (convex_halfSpace_le L.isLinear _)
    rintro _ ⟨w,hw,rfl⟩
    exact hle w hw
  exact fun _ hz => h hz

theorem upper_linear (ha : a ∈ Prod.fst '' latticeHull V) (hb : b ∈ Prod.fst '' latticeHull V)
    (hab : a < b) (hgap : ∀ v ∈ V, (v.1 : ℝ) ∈ Ioo a b →
      (v.2 : ℝ) ≠ upper (latticeHull V) v.1) :
    ∃ m c : ℝ, (∀ x ∈ Icc a b, upper (latticeHull V) x = m*x+c) ∧
      ∀ z ∈ latticeHull V, z.2 ≤ m*z.1+c := by
  have hk := compact_hull V
  have hc := convex_hull V
  let U := upper (latticeHull V)
  let m := (U b-U a)/(b-a)
  let c := U a-m*a
  have ea : m*a+c = U a := by dsimp [c]; ring
  have eb : m*b+c = U b := by
    have he : m*(b-a) = U b-U a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    dsimp [c]
    linarith
  have ma : (a,m*a+c) ∈ latticeHull V := ea.symm ▸ upper_mem hk ha
  have mb : (b,m*b+c) ∈ latticeHull V := eb.symm ▸ upper_mem hk hb
  have hn : V.Nonempty := by
    obtain ⟨z,hz,_⟩ := ha
    exact (image_nonempty.mp (convexHull_nonempty_iff.mp
      (show (convexHull ℝ (embed '' (V : Set _))).Nonempty from ⟨z,hz⟩)))
  obtain ⟨v,hv,hmax⟩ := support_max V hn m
  have hm : ((v.1 : ℝ), (v.2 : ℝ)) ∈ latticeHull V := mem_hull hv
  have hu : (v.2 : ℝ) = U v.1 := by
    apply le_antisymm (le_upper hk hm)
    have e := hmax _ (upper_mem hk (show (v.1 : ℝ) ∈ Prod.fst '' latticeHull V from
      ⟨_,hm,rfl⟩))
    change U v.1 - m*v.1 ≤ _ at e
    linarith
  have hvle : (v.2 : ℝ) ≤ m*v.1+c := by
    by_contra! h
    apply hgap v hv _ hu
    constructor
    · rcases lt_trichotomy (v.1 : ℝ) a with hl|he|hl
      · have hh := above_chord hc hk hm h mb (x := a)
          (by rw [openSegment_eq_Ioo (hl.trans hab)]; exact ⟨hl, hab⟩)
        exact False.elim (ea.not_lt hh)
      · rw [hu,he] at h
        exact False.elim (ea.not_lt h)
      · exact hl
    · rcases lt_trichotomy (v.1 : ℝ) b with hl|he|hl
      · exact hl
      · rw [hu,he] at h
        exact False.elim (eb.not_lt h)
      · have hh := above_chord hc hk hm h ma (x := b)
          (by rw [openSegment_symm, openSegment_eq_Ioo (hab.trans hl)]; exact ⟨hab,hl⟩)
        exact False.elim (eb.not_lt hh)
  have hall : ∀ z ∈ latticeHull V, z.2 ≤ m*z.1+c := fun z hz => by linarith [hmax z hz]
  refine ⟨m,c,?_,hall⟩
  intro x hx
  exact le_antisymm (hall _ (upper_mem hk (proj_Icc hc ha hb hx)))
    (le_upper hk (chord_mem hc ma mb hx))

end AlgebraicLifting.Intersection.Pick
