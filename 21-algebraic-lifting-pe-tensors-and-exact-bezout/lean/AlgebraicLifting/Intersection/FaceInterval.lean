import AlgebraicLifting.Intersection.FaceBasic
import AlgebraicLifting.Intersection.FaceLocal
import AlgebraicLifting.MixedVolume.BoundaryCases

/-! # Endpoint criterion for arbitrary one-dimensional input polytopes -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume

variable {K : Type} [Field K]

def lineBox (a b : ℕ) : Set (Fin 1 → ℝ) :=
  Set.Icc (fun _ => (a : ℝ)) (fun _ => (b : ℝ))

theorem line_box_mem {a b : ℕ} {x : Fin 1 → ℝ} :
    x ∈ lineBox a b ↔ (a : ℝ) ≤ x 0 ∧ x 0 ≤ (b : ℝ) := by
  constructor
  · exact fun h => ⟨h.1 0, h.2 0⟩
  exact fun h => ⟨fun j => by rw [Subsingleton.elim j 0]; exact h.1,
    fun j => by rw [Subsingleton.elim j 0]; exact h.2⟩

theorem line_box_of_bounds (P : MixedVolume.Poly (Fin 1)) {a b : ℕ}
    (hab : a ≤ b) (ha : (fun _ => a) ∈ P.verts) (hb : (fun _ => b) ∈ P.verts)
    (hs : ∀ v ∈ P.verts, a ≤ v 0 ∧ v 0 ≤ b) : P.body = lineBox a b := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨v,hv,rfl⟩
    exact line_box_mem.mpr ⟨Nat.cast_le.mpr (hs v hv).1, Nat.cast_le.mpr (hs v hv).2⟩
  intro x hx
  have h : x 0 ∈ segment ℝ (a : ℝ) (b : ℝ) := by
    rw [segment_eq_Icc (Nat.cast_le.mpr hab)]
    exact line_box_mem.mp hx
  obtain ⟨s,t,hs',ht',hst,he⟩ := h
  apply P.conv.segment_subset (hull_mem ha) (hull_mem hb)
  refine ⟨s,t,hs',ht',hst,?_⟩
  ext j
  rw [Subsingleton.elim j 0]
  exact he

theorem line_box_exists (P : MixedVolume.Poly (Fin 1)) :
    ∃ a b : ℕ, a ≤ b ∧ P.body = lineBox a b := by
  obtain ⟨u,hu,hmin⟩ := P.verts.exists_min_image (fun j => j 0) P.ne
  obtain ⟨v,hv,hmax⟩ := P.verts.exists_max_image (fun j => j 0) P.ne
  have hc (y : Fin 1 → ℕ) : (fun _ => y 0) = y := funext fun j =>
    congrArg y (Subsingleton.elim 0 j)
  exact ⟨u 0, v 0, hmin v hv, line_box_of_bounds P (hmin v hv)
    (by rwa [hc]) (by rwa [hc]) (fun y hy => ⟨hmin y hy, hmax y hy⟩)⟩

theorem line_volume (P : MixedVolume.Poly (Fin 1)) {a b : ℕ}
    (hab : a ≤ b) (h : P.body = lineBox a b) :
    mixedVolume (fun _ : Fin 1 => P.body) = ((b-a : ℕ) : ℝ) := by
  let Q : MixedVolume.Poly (Fin 1) := ⟨{fun _ => a,fun _ => b},by simp⟩
  have he : Q.body = lineBox a b := by
    apply line_box_of_bounds Q hab (by simp [Q]) (by simp [Q])
    intro v hv
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> simp [hab]
  have hh := mixedVolume_interval a (b-a)
  rw [Nat.add_sub_of_le hab] at hh
  rw [h,← he]
  exact hh

variable {P : MixedVolume.Poly (Fin 1)} {a b : ℕ}

/-- For either direction the active face is a single exponent. -/
theorem line_face (hab : a ≤ b) (h : P.body = lineBox a b) (w : Fin 1 → ℤ) (hw : w ≠ 0) :
    lowerFace P w =
      {embed (Finsupp.single (0 : Fin 1) (if 0 < w 0 then a else b))} := by
  have hw' : w 0 ≠ 0 := fun he => hw (funext fun j => by rw [Subsingleton.elim j 0]; exact he)
  have hl : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hs (y : Fin 1 → ℝ) : heightAt w y = (w 0 : ℝ) * y 0 := by simp [heightAt]
  ext x
  simp only [lowerFace, Set.mem_ofPred_eq, h, line_box_mem, hs, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩,hh⟩
    ext j
    rw [Subsingleton.elim j 0]
    simp only [embed, Finsupp.single_eq_same]
    split
    · next hp =>
      exact le_antisymm ((mul_le_mul_iff_right₀ (show 0 < (w 0 : ℝ) by exact_mod_cast hp)).mp
        (hh (fun _ => a) ⟨le_rfl,hl⟩)) ha
    · next hp =>
      have hn : (w 0 : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.mp hp) hw'
      apply le_antisymm hb
      have he : (w 0 : ℝ) * x 0 ≤ (w 0 : ℝ) * b := hh (fun _ => b) ⟨hl,le_rfl⟩
      by_contra! hlt
      exact (mul_lt_mul_of_neg_left hlt hn).not_ge he
  rintro rfl
  simp only [embed, Finsupp.single_eq_same]
  split
  · next hp =>
    exact ⟨⟨le_rfl,hl⟩,fun y hy => mul_le_mul_of_nonneg_left hy.1 (by positivity)⟩
  · next hp =>
    have hn : (w 0 : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hp
    exact ⟨⟨hl,le_rfl⟩,fun y hy => mul_le_mul_of_nonpos_left hy.2 hn⟩

theorem line_initial_eval (hab : a ≤ b) (h : P.body = lineBox a b)
    (p : MvPolynomial (Fin 1) K) (w : Fin 1 → ℤ) (hw : w ≠ 0) (x : Fin 1 → K) :
    eval x (initialForm P w p) =
      let n := if 0 < w 0 then a else b
      (lineEquiv K p).coeff n * x 0 ^ n := by
  rw [initialForm_of_singleton _ _ _ _ (line_face hab h w hw), eval_monomial,
    Finsupp.prod_single_index (by simp)]
  simp only [lineEquiv, coeff_uniqueAlgEquiv]
  rfl

theorem line_condition_iff (hab : a ≤ b) (h : P.body = lineBox a b)
    (p : MvPolynomial (Fin 1) K) :
    BernsteinCondition (fun _ => P) (fun _ => p) ↔
    (lineEquiv K p).coeff a ≠ 0 ∧ (lineEquiv K p).coeff b ≠ 0 := by
  constructor
  · intro hc
    constructor
    · intro he
      apply hc 1 one_ne_zero 1
      exact ⟨fun _ => one_ne_zero,fun _ => by
        rw [line_initial_eval hab h p 1 one_ne_zero]; simp; exact he⟩
    · intro he
      apply hc (-1) (neg_ne_zero.mpr one_ne_zero) 1
      exact ⟨fun _ => one_ne_zero,fun _ => by
        rw [line_initial_eval hab h p (-1) (neg_ne_zero.mpr one_ne_zero)]; simp; exact he⟩
  rintro ⟨ha,hb⟩ w hw x ⟨hx,hz⟩
  have he := hz 0
  rw [line_initial_eval hab h p w hw x] at he
  exact (mul_ne_zero (by split <;> assumption) (pow_ne_zero _ (hx 0))) he

end AlgebraicLifting.Intersection
