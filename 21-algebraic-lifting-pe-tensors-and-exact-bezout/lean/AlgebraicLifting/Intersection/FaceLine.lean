import AlgebraicLifting.Intersection.FaceInterval

/-! # Bernstein equality and strict drop on the algebraic torus of dimension one -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume

variable {K : Type} [Field K]

open scoped Classical in
def lineRoots (p : MvPolynomial (Fin 1) K) : Finset (Fin 1 → K) :=
  ((lineEquiv K p).roots.toFinset.erase 0).image fun t _ => t

theorem lineRoots_iff {p : MvPolynomial (Fin 1) K} (hp : p ≠ 0) (x : Fin 1 → K) :
    x ∈ lineRoots p ↔ TorusZero (fun _ => p) x := by
  classical
  have hp' : lineEquiv K p ≠ 0 := (map_ne_zero_iff _ (lineEquiv K).injective).mpr hp
  simp only [lineRoots, Finset.mem_image, Finset.mem_erase, Multiset.mem_toFinset,
    Polynomial.mem_roots hp']
  constructor
  · rintro ⟨t,⟨ht,hr⟩,rfl⟩
    exact ⟨fun _ => ht,fun _ => (line_eval p _).symm.trans hr⟩
  rintro ⟨hx,hr⟩
  exact ⟨x 0,⟨hx 0,(line_eval p x).trans (hr 0)⟩,
    funext fun j => congrArg x (Subsingleton.elim _ _)⟩

theorem lineRoots_isolated {p : MvPolynomial (Fin 1) K} (hp : p ≠ 0) {x : Fin 1 → K}
    (hx : x ∈ lineRoots p) : IsIsolatedZero (fun _ => p) x :=
  (line_multiplicity p hp x (((lineRoots_iff hp x).mp hx).2 0)).1

theorem line_degree_bounds {P : MixedVolume.Poly (Fin 1)} {a b : ℕ} (h : P.body = lineBox a b)
    {p : MvPolynomial (Fin 1) K} (hp : p ≠ 0) (hs : p ∈ slice K P.body) :
    a ≤ (lineEquiv K p).natTrailingDegree ∧ (lineEquiv K p).natDegree ≤ b := by
  have hp' : lineEquiv K p ≠ 0 := (map_ne_zero_iff _ (lineEquiv K).injective).mpr hp
  have hm (n : ℕ) (hn : n ∈ (lineEquiv K p).support) : a ≤ n ∧ n ≤ b := by
    rw [Polynomial.mem_support_iff, lineEquiv, coeff_uniqueAlgEquiv,
      ← mem_support_iff] at hn
    have hb := mem_slice.mp hs _ hn
    rw [h, line_box_mem] at hb
    change (a : ℝ) ≤ ((Finsupp.single (0 : Fin 1) n) 0 : ℕ) ∧
      (((Finsupp.single (0 : Fin 1) n) 0 : ℕ) : ℝ) ≤ b at hb
    simpa using hb
  exact ⟨(hm _ (Polynomial.natTrailingDegree_mem_support_of_ne_zero hp')).1,
    (hm _ (Polynomial.natDegree_mem_support_of_ne_zero hp')).2⟩

variable [IsAlgClosed K]

theorem line_mass {p : MvPolynomial (Fin 1) K} (hp : p ≠ 0) :
    (∑ x ∈ lineRoots p, multiplicity (fun _ => p) x) +
      (lineEquiv K p).natTrailingDegree = (lineEquiv K p).natDegree := by
  classical
  let g := lineEquiv K p
  have hg : g ≠ 0 := (map_ne_zero_iff _ (lineEquiv K).injective).mpr hp
  have hc : ∑ a ∈ g.roots.toFinset, g.rootMultiplicity a = g.natDegree := by
    simp_rw [← Polynomial.count_roots]
    exact g.roots.toFinset_sum_count_eq.trans
      (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
  have hs : (∑ x ∈ lineRoots p, multiplicity (fun _ => p) x) =
      ∑ t ∈ g.roots.toFinset.erase 0, g.rootMultiplicity t := by
    rw [lineRoots, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t ht
      have ht' := (Polynomial.mem_roots hg).mp
        (Multiset.mem_toFinset.mp (Finset.mem_erase.mp ht).2)
      exact (line_multiplicity p hp (fun _ => t) ((line_eval p _).symm.trans ht')).2
    · intro s _ t _ he
      exact congrFun he 0
  rw [hs, ← Polynomial.rootMultiplicity_eq_natTrailingDegree']
  by_cases hz : 0 ∈ g.roots.toFinset
  · exact (Finset.sum_erase_add _ (fun t => g.rootMultiplicity t) hz).trans hc
  have hn : ¬ g.IsRoot 0 := fun hr =>
    hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hr))
  rw [Finset.erase_eq_of_notMem hz, Polynomial.rootMultiplicity_eq_zero hn, add_zero, hc]

/-- Exactness is equivalent to the facial condition for a nonzero row,
even when the point set is empty or all roots are multiple. -/
theorem line_exact_iff (P : MixedVolume.Poly (Fin 1)) (p : MvPolynomial (Fin 1) K)
    (hp : p ≠ 0) (hs : p ∈ slice K P.body) :
    ((∑ x ∈ lineRoots p, multiplicity (fun _ => p) x : ℕ) : ℝ) =
      mixedVolume (fun _ : Fin 1 => P.body) ↔
    BernsteinCondition (fun _ => P) (fun _ => p) := by
  obtain ⟨a,b,hab,h⟩ := line_box_exists P
  rw [line_volume P hab h, Nat.cast_inj, line_condition_iff hab h]
  obtain ⟨hl,hu⟩ := line_degree_bounds h hp hs
  have hm := line_mass hp
  have hg : lineEquiv K p ≠ 0 := (map_ne_zero_iff _ (lineEquiv K).injective).mpr hp
  constructor
  · intro he
    have ha : a = (lineEquiv K p).natTrailingDegree := by omega
    have hb : b = (lineEquiv K p).natDegree := by omega
    rw [ha,hb]
    exact ⟨Polynomial.mem_support_iff.mp (Polynomial.natTrailingDegree_mem_support_of_ne_zero hg),
      Polynomial.mem_support_iff.mp (Polynomial.natDegree_mem_support_of_ne_zero hg)⟩
  rintro ⟨ha,hb⟩
  have hlo := Polynomial.natTrailingDegree_le_of_ne_zero ha
  have hhi := Polynomial.le_natDegree_of_ne_zero hb
  omega

/-- A missing endpoint gives strict inequality. -/
theorem line_strict_drop (P : MixedVolume.Poly (Fin 1)) (p : MvPolynomial (Fin 1) K)
    (hp : p ≠ 0) (hs : p ∈ slice K P.body)
    (hbad : ¬ BernsteinCondition (fun _ => P) (fun _ => p)) :
    ((∑ x ∈ lineRoots p, multiplicity (fun _ => p) x : ℕ) : ℝ) <
      mixedVolume (fun _ : Fin 1 => P.body) := by
  refine lt_of_le_of_ne ?_ (mt (line_exact_iff P p hp hs).mp hbad)
  obtain ⟨a,b,hab,h⟩ := line_box_exists P
  rw [line_volume P hab h, Nat.cast_le]
  obtain ⟨hl,hu⟩ := line_degree_bounds h hp hs
  have hm := line_mass hp
  omega

/-- All torus solutions are isolated and their local lengths sum to the
mixed volume over any algebraically closed field. -/
theorem bernsteinLine (P : Fin 1 → MixedVolume.Poly (Fin 1))
    (f : Fin 1 → MvPolynomial (Fin 1) K)
    (hs : ∀ i, f i ∈ slice K (P i).body) (hc : BernsteinCondition P f) :
    ∃ Z : Finset (Fin 1 → K), (∀ x, x ∈ Z ↔ TorusZero f x) ∧
      (∀ x ∈ Z, IsIsolatedZero f x) ∧
      ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) = mixedVolume (fun i => (P i).body) := by
  suffices hh : ∀ (Q : MixedVolume.Poly (Fin 1)) (p : MvPolynomial (Fin 1) K),
      p ∈ slice K Q.body → BernsteinCondition (fun _ => Q) (fun _ => p) →
      ∃ Z : Finset (Fin 1 → K), (∀ x, x ∈ Z ↔ TorusZero (fun _ => p) x) ∧
        (∀ x ∈ Z, IsIsolatedZero (fun _ => p) x) ∧
        ((∑ x ∈ Z, multiplicity (fun _ => p) x : ℕ) : ℝ) =
          mixedVolume (fun _ : Fin 1 => Q.body) by
    have hP : (fun _ : Fin 1 => P 0) = P := funext fun j => congrArg P (Subsingleton.elim _ _)
    have hf : (fun _ : Fin 1 => f 0) = f := funext fun j => congrArg f (Subsingleton.elim _ _)
    rw [← hP, ← hf] at hc ⊢
    exact hh _ _ (hs 0) hc
  intro Q p hsup hcond
  obtain ⟨a,b,hab,h⟩ := line_box_exists Q
  have hp : p ≠ 0 := by
    intro he
    have ha := ((line_condition_iff hab h p).mp hcond).1
    rw [he, map_zero, Polynomial.coeff_zero] at ha
    exact ha rfl
  exact ⟨_, lineRoots_iff hp, fun _ hx => lineRoots_isolated hp hx,
    (line_exact_iff Q p hp hsup).mpr hcond⟩

end AlgebraicLifting.Intersection
