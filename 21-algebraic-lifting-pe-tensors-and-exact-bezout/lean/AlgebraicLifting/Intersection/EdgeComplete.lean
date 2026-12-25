import AlgebraicLifting.Intersection.EdgeGeometry

/-! # Completeness of the edge enumeration

Every primitive integral direction with a positive-dimensional
support face occurs exactly once. In particular collinear generators
do not create repeated edges. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

def decode (n : ℤ × ℤ) : Direction :=
  if 0 < n.2 then .inl (.inl (-(n.1 : ℝ) / n.2)) else
  if n.2 < 0 then .inl (.inr ((n.1 : ℝ) / n.2)) else
  .inr (decide (0 < n.1))

theorem decode_normal (P : Polygon) {e : Direction} (he : e ∈ P.edges) :
    decode (P.normal e) = e := by
  have h := (Finset.mem_filter.mp he).2
  rcases e with (s|s)|(_|_)
  · have hx := P.length_ne (s := s) h
    have hp := P.stepX_pos hx
    have hn := (Int.cast_pos (R := ℝ)).mpr hp
    simp [normal,decode,hp,P.stepY_eq hx,mul_div_cancel_right₀ _ hn.ne']
  · have hx := P.flip.length_ne (s := s) h
    have hp := P.flip.stepX_pos hx
    have hn := (Int.cast_pos (R := ℝ)).mpr hp
    simp [normal,decode,hp,not_lt.mpr hp.le,P.flip.stepY_eq hx,mul_div_cancel_right₀ _ hn.ne']
  · simp [normal,decode]
  · simp [normal,decode]

theorem normal_inj (P : Polygon) : Set.InjOn P.normal (P.edges : Set Direction) := by
  intro e he f hf h
  rw [← P.decode_normal he, ← P.decode_normal hf, h]

theorem exposed_nontrivial (P : Polygon) {e : Direction} (he : e ∈ P.edges) :
    (P.exposed (P.normal e)).Nontrivial := by
  rw [P.exposed_segment he]
  refine ⟨_,left_mem_segment _ _ _,_,right_mem_segment _ _ _,?_⟩
  intro h
  apply P.edge_endpoints_ne he
  exact Prod.ext (Int.cast_injective (α := ℝ) (congrArg Prod.fst h))
    (Int.cast_injective (α := ℝ) (congrArg Prod.snd h))

theorem upper_nontrivial (P : Polygon) {s : ℝ} (h : (P.upperFace s).Nontrivial) :
    s ∈ P.slopes ∧ 0 < P.dx s := by
  have hn : P.left s ≠ P.right s := by
    intro he
    rw [upperFace_eq, he, segment_same] at h
    exact subsingleton_singleton.not_nontrivial h
  exact ⟨by_contradiction fun h' => hn (P.zero_chord h'),
    sub_pos.mpr ((P.ordered s).lt_of_ne (fun hx => hn (eq_of_score (P.score_right s).symm hx)))⟩

theorem positive_face (P : Polygon) {a b : ℤ} (hb : 0 < b) :
    P.exposed (a,b) = P.upperFace (-(a : ℝ)/b) := by
  let s := -(a : ℝ)/b
  have hpos : 0 < (b : ℝ) := Int.cast_pos.mpr hb
  have he (z : ℝ × ℝ) : pairing (a,b) z = b*(z.2 - s*z.1) := by
    simp only [pairing,s]
    field_simp
    ring
  have hh : P.h (a,b) = b * P.support s := by
    apply le_antisymm
    · apply Finset.sup'_le P.ne
      intro p hp
      rw [he]
      exact mul_le_mul_of_nonneg_left (P.score_le s hp) hpos.le
    have H := P.le_h (a,b) (Pick.mem_hull (P.left_mem s))
    rw [he] at H
    exact H
  ext z
  simp only [exposed, upperFace, mem_ofPred_eq, he, hh, mul_right_inj' hpos.ne', s]

theorem primitive_ratio {a b u v : ℤ} (hb : 0 < b) (hu : 0 < u)
    (hn : Int.gcd a b = 1) (hm : Int.gcd u v = 1)
    (he : (v : ℝ) = (-(a : ℝ)/b)*u) : -v = a ∧ u = b := by
  have h : u * a = -(b*v) := by
    apply Int.cast_injective (α := ℝ)
    have hb' := (Int.cast_pos (R := ℝ)).mpr hb
    rw [Int.cast_mul, Int.cast_neg, Int.cast_mul, he]
    field_simp
  have hk := Int.gcd_mul_left u a b
  rw [h, mul_comm u b, show Int.gcd (-(b*v)) (b*u) = Int.gcd (b*v) (b*u) by
    simp [Int.gcd], Int.gcd_mul_left, Int.gcd_comm v u, hm, hn, mul_one, mul_one] at hk
  have hu' : u = b := by
    have he' := congrArg Nat.cast (α := ℕ) (β := ℤ) hk
    rw [Int.natAbs_of_nonneg hb.le, Int.natAbs_of_nonneg hu.le] at he'
    exact he'.symm
  subst u
  exact ⟨mul_left_cancel₀ hb.ne' (by rw [mul_neg,h]),rfl⟩

theorem positive_complete (P : Polygon) {a b : ℤ} (hb : 0 < b) (hn : Int.gcd a b = 1)
    (h : (P.exposed (a,b)).Nontrivial) :
    let s := -(a : ℝ)/b
    s ∈ P.slopes ∧ 0 < P.length s ∧ -P.stepY s = a ∧ P.stepX s = b := by
  rw [P.positive_face hb] at h
  obtain ⟨hs,hx⟩ := P.upper_nontrivial h
  exact ⟨hs,P.length_pos hx,primitive_ratio hb (P.stepX_pos hx) hn (P.primitive hx)
    (P.stepY_eq hx)⟩

theorem vertical_pos (P : Polygon) {a : ℤ}
    (h : {z ∈ P.body | z.1 = a}.Nontrivial) : P.height a ≠ 0 := by
  intro he
  rw [height, roof, roof, body_flip] at he
  have hk : IsCompact P.body := Pick.compact_hull _
  have hy {z : ℝ × ℝ} (hz : z ∈ P.body) (hx : z.1 = a) : z.2 = P.roof a := by
    have ht : ((a : ℝ),z.2) ∈ P.body := by rw [← hx]; exact hz
    rw [roof]
    linarith only [he,Pick.lower_le hk ht,Pick.le_upper hk ht]
  obtain ⟨p,⟨hp,hp'⟩,q,⟨hq,hq'⟩,hn⟩ := h
  exact hn (Prod.ext (hp'.trans hq'.symm) ((hy hp hp').trans (hy hq hq').symm))

theorem normal_complete (P : Polygon) (n : ℤ × ℤ)
    (hn : Int.gcd n.1 n.2 = 1) (h : (P.exposed n).Nontrivial) :
    ∃ e ∈ P.edges, P.normal e = n := by
  obtain ⟨a,b⟩ := n
  change Int.gcd a b = 1 at hn
  rcases lt_trichotomy b 0 with hb|hb|hb
  · have hm : Int.gcd a (-b) = 1 := by simpa [Int.gcd] using hn
    have hf : (P.flip.exposed (a,-b)).Nontrivial := by
      have he := P.exposed_flip a (-b)
      rw [neg_neg] at he
      rw [he] at h
      by_contra! hs
      exact (hs.image _).not_nontrivial h
    obtain ⟨hs,hl,ha,hb'⟩ := P.flip.positive_complete (neg_pos.mpr hb) hm hf
    refine ⟨.inl (.inr (-(a : ℝ)/(-b : ℤ))),?_,?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hs), hl⟩
    rw [normal,ha,hb',neg_neg]
  · subst b
    rw [Int.gcd_zero_right, Int.natAbs_eq_iff] at hn
    rcases hn with rfl|rfl
    · simp only [Nat.cast_one, exposed, pairing, Int.cast_one, Int.cast_zero, zero_mul,
        add_zero, one_mul, P.h_right] at h
      refine ⟨.inr true, Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr
        (Finset.mem_univ _),Int.natAbs_pos.mpr ?_⟩, by simp [normal]⟩
      intro he
      apply P.vertical_pos h
      rw [← P.cast_riseR,he,Int.cast_zero]
    · simp only [Nat.cast_one, exposed, pairing, Int.cast_neg, Int.cast_one, Int.cast_zero,
        zero_mul, add_zero, neg_one_mul, P.h_left, neg_inj] at h
      refine ⟨.inr false, Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr
        (Finset.mem_univ _),Int.natAbs_pos.mpr ?_⟩, by simp [normal]⟩
      intro he
      apply P.vertical_pos h
      rw [← P.cast_riseL,he,Int.cast_zero]
  obtain ⟨hs,hl,ha,hb'⟩ := P.positive_complete hb hn h
  refine ⟨.inl (.inl (-(a : ℝ)/b)),?_,?_⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hs), hl⟩
  rw [normal,ha,hb']

theorem normals_iff (P : Polygon) (n : ℤ × ℤ) :
    n ∈ P.edges.image P.normal ↔ Int.gcd n.1 n.2 = 1 ∧ (P.exposed n).Nontrivial := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨P.normal_primitive he,P.exposed_nontrivial he⟩
  exact fun h => P.normal_complete n h.1 h.2

end Polygon
end AlgebraicLifting.Intersection.Edge
