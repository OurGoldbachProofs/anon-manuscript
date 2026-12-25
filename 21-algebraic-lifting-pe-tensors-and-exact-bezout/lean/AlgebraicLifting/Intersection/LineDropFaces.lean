import AlgebraicLifting.Intersection.LineDropLocal
import AlgebraicLifting.MixedVolume.BlockExamples

/-! # The facial systems of a line and a rectangle -/

noncomputable section
namespace AlgebraicLifting.Intersection.Drop
open MvPolynomial MixedVolume Finset
variable {K : Type} [Field K]

def box (A D : ℕ) : Set (Fin 2 → ℝ) := Set.Icc 0 (embed ![A,D])

theorem mem_box {A D : ℕ} {u : Fin 2 → ℝ} :
    u ∈ box A D ↔ 0 ≤ u 0 ∧ u 0 ≤ A ∧ 0 ≤ u 1 ∧ u 1 ≤ D := by
  simp [box,Set.mem_Icc,Pi.le_def,Fin.forall_fin_two,embed,and_assoc,and_left_comm]

theorem mem_line {u : Fin 2 → ℝ} :
    u ∈ box 1 0 ↔ 0 ≤ u 0 ∧ u 0 ≤ 1 ∧ u 1 = 0 := by
  rw [mem_box,Nat.cast_one,Nat.cast_zero]
  exact and_congr_right' (and_congr_right' (by exact ⟨fun h => le_antisymm h.2 h.1,
    fun h => ⟨h.ge,h.le⟩⟩))

theorem height_line (w : Fin 2 → ℤ) {u : Fin 2 → ℝ} (hu : u ∈ box 1 0) :
    heightAt w u = w 0 * u 0 := by
  simp [heightAt,Fin.sum_univ_two,(mem_line.mp hu).2.2]

theorem line_mem (a : K) {P : MixedVolume.Poly (Fin 2)} (hp : P.body = box 1 0) :
    (X 0 - C a : Bivar K) ∈ slice K P.body := by
  rw [hp]
  apply Submodule.sub_mem
  · rw [X]
    exact (monomial_mem_restrictSupport K).mpr (Or.inl (show
      embed (Finsupp.single (0 : Fin 2) (1 : ℕ)) ∈ box 1 0 by simp [mem_line,embed]))
  · rw [← monomial_zero']
    exact (monomial_mem_restrictSupport K).mpr
      (Or.inl (show embed (0 : Fin 2 →₀ ℕ) ∈ box 1 0 by simp [mem_line,embed]))

theorem initial_line (a : K) {P : MixedVolume.Poly (Fin 2)} (hp : P.body = box 1 0)
    (w : Fin 2 → ℤ) (hw : w 0 = 0) :
    initialForm P w (X 0 - C a) = X 0 - C a := by
  have h (e) (he : e ∈ (X 0 - C a : Bivar K).support) : embed e ∈ lowerFace P w := by
    have hm := mem_slice.mp (line_mem a hp) _ he
    refine ⟨hm, fun y hy => ?_⟩
    rw [hp] at hm hy
    simp [height_line w hm,height_line w hy,hw]
  ext e
  rw [coeff_initialForm]
  split
  · rfl
  · next hn => exact (notMem_support_iff.mp (mt (h e) hn)).symm

theorem origin_face {P : MixedVolume.Poly (Fin 2)} (hp : P.body = box 1 0)
    (w : Fin 2 → ℤ) :
    embed (0 : Exponent) ∈ lowerFace P w ↔ 0 ≤ w 0 := by
  have h₀ : embed (0 : Exponent) ∈ box 1 0 := by simp [mem_line,embed]
  have h₁ : embed (Finsupp.single (0 : Fin 2) (1 : ℕ)) ∈ box 1 0 := by simp [mem_line,embed]
  constructor
  · intro h
    have he := h.2 _ (hp.ge h₁)
    rw [height_line w h₀,height_line w h₁] at he
    simpa [embed] using he
  · intro h
    refine ⟨hp.ge h₀, fun y hy => ?_⟩
    rw [height_line w h₀,height_line w (hp.le hy)]
    simpa [embed] using mul_nonneg (Int.cast_nonneg (R := ℝ) h) (mem_line.mp (hp.le hy)).1

theorem endpoint_face {P : MixedVolume.Poly (Fin 2)} (hp : P.body = box 1 0)
    (w : Fin 2 → ℤ) :
    embed (Finsupp.single (0 : Fin 2) (1 : ℕ)) ∈ lowerFace P w ↔ w 0 ≤ 0 := by
  have h₀ : embed (0 : Exponent) ∈ box 1 0 := by simp [mem_line,embed]
  have h₁ : embed (Finsupp.single (0 : Fin 2) (1 : ℕ)) ∈ box 1 0 := by simp [mem_line,embed]
  constructor
  · intro h
    have he := h.2 _ (hp.ge h₀)
    rw [height_line w h₁,height_line w h₀] at he
    simpa [embed] using he
  · intro h
    refine ⟨hp.ge h₁, fun y hy => ?_⟩
    rw [height_line w h₁,height_line w (hp.le hy)]
    have he := mul_le_mul_of_nonpos_left (mem_line.mp (hp.le hy)).2.1
      (show (w 0 : ℝ) ≤ 0 by exact_mod_cast h)
    simpa [embed] using he

theorem face_line_formula (a : K) {P : MixedVolume.Poly (Fin 2)} (hp : P.body = box 1 0)
    (w : Fin 2 → ℤ) :
    initialForm P w (X 0 - C a) =
      (if w 0 ≤ 0 then X 0 else 0) - (if 0 ≤ w 0 then C a else 0) := by
  ext e
  rw [coeff_initialForm,coeff_sub,coeff_sub]
  by_cases he : e = 0
  · subst e
    simp only [origin_face hp]
    split_ifs <;> simp
  by_cases hv : e = Finsupp.single 0 1
  · subst e
    simp only [endpoint_face hp]
    split_ifs <;> simp [Ne.symm he]
  split_ifs <;> simp [coeff_X,coeff_C,Ne.symm he,Ne.symm hv]

theorem face_line_zero {a : K} (ha : a ≠ 0) {P : MixedVolume.Poly (Fin 2)}
    (hp : P.body = box 1 0) (w : Fin 2 → ℤ) (x : Fin 2 → K) (hx : x 0 ≠ 0)
    (he : eval x (initialForm P w (X 0 - C a)) = 0) : w 0 = 0 ∧ x 0 = a := by
  rw [face_line_formula a hp] at he
  rcases lt_trichotomy (w 0) 0 with h|h|h
  · simp [h.le,h.not_ge,hx] at he
  · exact ⟨h,by simpa [h,sub_eq_zero] using he⟩
  · simp [h.le,h.not_ge,ha] at he

theorem height_vertical (w : Fin 2 → ℤ) (hw : w 0 = 0) (u : Fin 2 → ℝ) :
    heightAt w u = w 1 * u 1 := by simp [heightAt,Fin.sum_univ_two,hw]

theorem box_face {P : MixedVolume.Poly (Fin 2)} {A D t : ℕ} (hp : P.body = box A D)
    {w : Fin 2 → ℤ} (hw : w 0 = 0)
    (ht : 0 < w 1 ∧ t = 0 ∨ w 1 < 0 ∧ t = D) (u : Fin 2 → ℝ) (hu : u ∈ P.body) :
    u ∈ lowerFace P w ↔ u 1 = t := by
  have hv : ![0,(t : ℝ)] ∈ P.body := by
    rw [hp,mem_box]
    rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  constructor
  · intro h
    have he := h.2 _ hv
    rw [height_vertical w hw,height_vertical w hw,Matrix.cons_val_one] at he
    obtain ⟨_,_,h₁,h₂⟩ := mem_box.mp (hp.le hu)
    rcases ht with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact le_antisymm ((mul_le_mul_iff_right₀ (show (0 : ℝ) < w 1 by exact_mod_cast h)).mp he)
        (by simpa using h₁)
    · exact le_antisymm h₂
        (le_of_not_gt fun e => he.not_gt (mul_lt_mul_of_neg_left e (by exact_mod_cast h)))
  · intro he
    refine ⟨hu,fun v hv => ?_⟩
    rw [height_vertical w hw,height_vertical w hw,he]
    obtain ⟨_,_,h₁,h₂⟩ := mem_box.mp (hp.le hv)
    rcases ht with ⟨h,rfl⟩|⟨h,rfl⟩
    · rw [Nat.cast_zero, mul_zero]
      exact mul_nonneg (Int.cast_nonneg h.le) h₁
    · exact mul_le_mul_of_nonpos_left h₂ (by exact_mod_cast h.le)

theorem box_initial {P : MixedVolume.Poly (Fin 2)} {A D t : ℕ}
    (hp : P.body = box A D) {p : Bivar K} (hs : p ∈ slice K P.body)
    {w : Fin 2 → ℤ} (hw : w 0 = 0) (ht : 0 < w 1 ∧ t = 0 ∨ w 1 < 0 ∧ t = D) :
    initialForm P w p = horizontal p t := by
  classical
  unfold initialForm horizontal
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro e he
  rw [box_face hp hw ht _ (mem_slice.mp hs e he)]
  exact Nat.cast_inj

end AlgebraicLifting.Intersection.Drop
