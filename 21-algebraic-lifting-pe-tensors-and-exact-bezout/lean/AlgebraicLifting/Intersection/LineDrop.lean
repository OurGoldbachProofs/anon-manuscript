import AlgebraicLifting.Intersection.LineDropFaces

/-! # A strict two-dimensional Bernstein bound

The first equation is a translated coordinate line. The second may
have arbitrary coefficients and arbitrary support in a prescribed
rectangle. A common facial zero in any nonzero direction implies a
loss of at least one from the mixed volume.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Drop
open MvPolynomial MixedVolume Finset
variable {K : Type} [Field K]

variable {P : Fin 2 → MixedVolume.Poly (Fin 2)} {A D : ℕ}

theorem line_rectangle_volume (h₀ : (P 0).body = box 1 0) (h₁ : (P 1).body = box A D) :
    mixedVolume (fun i => (P i).body) = (D : ℝ) := by
  let d : Fin 2 → Fin 2 → ℕ := ![![1,0],![A,D]]
  have he : (fun i => (P i).body) = fun i => Set.Icc 0 (embed (d i)) := by
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have hh := DFunLike.congr_fun h 0
    simp at hh
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_perm,Fintype.card_fin,card_insert_of_notMem
      (notMem_singleton.mpr hne),card_singleton]
    decide
  rw [he, mixedVolume_boxes, Matrix.permanent,hu,sum_insert (notMem_singleton.mpr hne),sum_singleton]
  simp [Fin.prod_univ_two,d]

theorem strict_degree {a : K} (ha : a ≠ 0) {p : Bivar K} (h₀ : (P 0).body = box 1 0)
    (h₁ : (P 1).body = box A D) (hs : p ∈ slice K (P 1).body)
    (hbad : ¬ BernsteinCondition P (pair a p))
    (Z : Finset (Fin 2 → K)) (hz : ∀ z ∈ Z, z 1 ≠ 0)
    (hi : ∀ z ∈ Z, IsIsolatedZero (pair a p) z) :
    ∑ z ∈ Z, multiplicity (pair a p) z ≤ D-1 := by
  unfold BernsteinCondition at hbad
  push Not at hbad
  obtain ⟨w,hw,x,hx,hf⟩ := hbad
  obtain ⟨hw₀,he⟩ := face_line_zero ha h₀ w x (hx 0) (hf 0)
  subst a
  have hd (e) (h : e ∈ p.support) : e 1 ≤ D :=
    Nat.cast_le (α := ℝ) |>.mp (mem_box.mp (h₁.le (mem_slice.mp hs e h))).2.2.2
  have h : eval x (initialForm (P 1) w p) = 0 := hf 1
  rcases lt_trichotomy (w 1) 0 with ht|ht|ht
  · rw [box_initial h₁ hs hw₀ (Or.inr ⟨ht,rfl⟩)] at h
    exact degree_multiplicity_loss p x (r := 0) (Or.inr ⟨rfl,rfl⟩) hd (hx 1) h Z hz hi
  · exact False.elim (hw (funext fun i => by fin_cases i; exact hw₀; exact ht))
  rw [box_initial h₁ hs hw₀ (Or.inl ⟨ht,rfl⟩)] at h
  exact degree_multiplicity_loss p x (r := 1) (Or.inl ⟨rfl,rfl⟩) hd (hx 1) h Z hz hi

theorem strict_bernstein {a : K} (ha : a ≠ 0) {p : Bivar K} (h₀ : (P 0).body = box 1 0)
    (h₁ : (P 1).body = box A D) (hD : 0 < D) (hs : p ∈ slice K (P 1).body)
    (hbad : ¬ BernsteinCondition P (pair a p))
    (Z : Finset (Fin 2 → K)) (hz : ∀ z ∈ Z, TorusZero (pair a p) z)
    (hi : ∀ z ∈ Z, IsIsolatedZero (pair a p) z) :
    ((∑ z ∈ Z, multiplicity (pair a p) z : ℕ) : ℝ) <
      mixedVolume (fun i => (P i).body) := by
  rw [line_rectangle_volume h₀ h₁,Nat.cast_lt]
  exact lt_of_le_of_lt (strict_degree ha h₀ h₁ hs hbad Z (fun z h => (hz z h).1 1) hi)
    (Nat.sub_lt hD Nat.one_pos)

end AlgebraicLifting.Intersection.Drop
