import CentralSimpleAlgebrasAndCubics.CyclicPresentation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

variable {F : Type*} [Field F]

variable {A : Type*} [Ring A] [Algebra F A]

theorem scalar_mem (I : TwoSidedIdeal A) (c : F) {x : A} (h : x ∈ I) : c • x ∈ I := by
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ _ h

/-- Isolate one eigenspace inside a two-sided ideal by successively killing the other weights. -/
theorem isolate {ι : Type*} (s : Finset ι) (I : TwoSidedIdeal A) (l r : A)
    (e : ι → F) (he : Function.Injective e) (v : ι → A)
    (hv : ∀ i, l * v i * r = e i • v i) (hs : ∑ i ∈ s, v i ∈ I) (i : ι) (hi : i ∈ s) :
    v i ∈ I := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases h : ∃ j ∈ s, j ≠ i
    · obtain ⟨j,hj,hn⟩ := h
      let u : ι → A := fun k => (e k - e j) • v k
      have hu (k : ι) : l * u k * r = e k • u k := by
        unfold u
        rw [mul_smul_comm, smul_mul_assoc, hv, smul_comm]
      have hm : ∑ k ∈ s.erase j, u k ∈ I := by
        have hz : u j = 0 := by simp [u]
        rw [Finset.sum_erase_eq_sub hj, hz, sub_zero]
        have hsum : ∑ k ∈ s, u k = l * (∑ k ∈ s, v k) * r - e j • ∑ k ∈ s, v k := by
          simp only [u, sub_smul, Finset.mul_sum, Finset.sum_mul, hv, Finset.smul_sum,
            Finset.sum_sub_distrib]
        rw [hsum]
        exact I.sub_mem (I.mul_mem_right _ _ (I.mul_mem_left _ _ hs)) (scalar_mem I _ hs)
      have hnz := sub_ne_zero.mpr (he.ne hn.symm)
      have h' := ih _ (Finset.erase_ssubset hj) u hu hm (Finset.mem_erase.mpr ⟨hn.symm,hi⟩)
      simpa [u, inv_smul_smul₀ hnz] using scalar_mem I (e i - e j)⁻¹ h'
    · have h' : s = {i} := by
        ext j
        exact ⟨fun hj => Finset.mem_singleton.mpr (by by_contra hn; exact h ⟨j,hj,hn⟩),
          fun hj => (Finset.mem_singleton.mp hj).symm ▸ hi⟩
      simpa [h'] using hs

theorem fixed_component {ι : Type*} [Fintype ι] (l r : A) (e : ι → F)
    (he : Function.Injective e) (v : ι → A) (hv : ∀ i, l * v i * r = e i • v i)
    (j : ι) (h : l * (∑ i, v i) * r = e j • ∑ i, v i) : ∑ i, v i = v j := by
  let u : ι → A := fun i => (e i - e j) • v i
  have hu (i : ι) : l * u i * r = e i • u i := by
    unfold u
    rw [mul_smul_comm, smul_mul_assoc, hv, smul_comm]
  have hz : ∑ i, u i ∈ (⊥ : TwoSidedIdeal A) := by
    rw [TwoSidedIdeal.mem_bot]
    simp only [Finset.mul_sum, Finset.sum_mul, hv, Finset.smul_sum] at h
    simp only [u, sub_smul, Finset.sum_sub_distrib, h, sub_self]
  apply Fintype.sum_eq_single j
  intro i hi
  have hi' := (TwoSidedIdeal.mem_bot A).mp (isolate _ _ l r e he u hu hz i (Finset.mem_univ _))
  exact (smul_eq_zero.mp hi').resolve_left (sub_ne_zero.mpr (he.ne hi))

variable {a b ω : F}

def weight (s ω : F) (i : Fin 3) := s * ω ^ i.val

theorem distinct {s : F} (hs : s ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    Function.Injective (weight s ω) := by
  intro i j h
  exact Fin.ext (hw.pow_inj i.isLt j.isLt (mul_left_cancel₀ hs h))

variable (a b ω)

theorem eigen_Y (i j : Fin 3) :
    Y a b ω * word a b ω (i,j) * Y a b ω ^ 2 = weight b ω i • word a b ω (i,j) := by
  unfold word weight
  dsimp only
  rw [← mul_assoc, y_mul_xpow, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc,
    ← pow_add, ← pow_succ', show (j.val + 2) + 1 = j.val + 3 by omega,
    pow_add, cubeY, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm,
    smul_smul, mul_comm (ω ^ _)]

theorem eigen_X (i j : Fin 3) :
    X a b ω ^ 2 * word a b ω (i,j) * X a b ω = weight a ω j • word a b ω (i,j) := by
  unfold word weight
  dsimp only
  rw [mul_assoc, mul_assoc, ypow_mul_x, mul_smul_comm, mul_smul_comm, ← mul_assoc,
    ← mul_assoc, ← pow_add, ← pow_succ, show (2 + i.val) + 1 = 3 + i.val by omega,
    pow_add, cubeX, ← Algebra.smul_def, smul_mul_assoc, smul_smul, mul_comm (ω ^ _)]

theorem eigen_row (c : Fin 3 × Fin 3 → F) (i : Fin 3) :
    Y a b ω * (∑ j, c (i,j) • word a b ω (i,j)) * Y a b ω ^ 2 =
      weight b ω i • (∑ j, c (i,j) • word a b ω (i,j)) := by
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, smul_mul_assoc, eigen_Y, smul_comm]

theorem eigen_col (c : Fin 3 × Fin 3 → F) (i j : Fin 3) :
    X a b ω ^ 2 * (c (i,j) • word a b ω (i,j)) * X a b ω =
      weight a ω j • (c (i,j) • word a b ω (i,j)) := by
  rw [mul_smul_comm, smul_mul_assoc, eigen_X, smul_comm]

variable {a b ω}

theorem extract (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3)
    (I : TwoSidedIdeal (Symbol a b ω)) (c : Fin 3 × Fin 3 → F)
    (h : ∑ ij, c ij • word a b ω ij ∈ I) (ij : Fin 3 × Fin 3) : c ij • word a b ω ij ∈ I := by
  rw [Fintype.sum_prod_type] at h
  have hrow := isolate _ I _ _ _ (distinct hb hw) _ (eigen_row a b ω c) h ij.1 (Finset.mem_univ _)
  exact isolate _ I _ _ _ (distinct ha hw) _ (eigen_col a b ω c ij.1) hrow ij.2 (Finset.mem_univ _)

theorem word_unit (ha : a ≠ 0) (hb : b ≠ 0) (ω : F) (ij : Fin 3 × Fin 3) :
    IsUnit (word a b ω ij) := by
  have hx : IsUnit (X a b ω) := by
    rw [← isUnit_pow_iff (show 3 ≠ 0 by decide), cubeX]
    exact (isUnit_iff_ne_zero.mpr ha).map _
  have hy : IsUnit (Y a b ω) := by
    rw [← isUnit_pow_iff (show 3 ≠ 0 by decide), cubeY]
    exact (isUnit_iff_ne_zero.mpr hb).map _
  exact (hx.pow _).mul (hy.pow _)

theorem independent [Nontrivial (Symbol a b ω)]
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) : LinearIndependent F (word a b ω) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ij
  have h := extract ha hb hw ⊥ c ((TwoSidedIdeal.mem_bot _).mpr hc) ij
  exact (smul_eq_zero.mp ((TwoSidedIdeal.mem_bot _).mp h)).resolve_right (word_unit ha hb ω ij).ne_zero

theorem simple_of_nonzero [Nontrivial (Symbol a b ω)]
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) : IsSimpleRing (Symbol a b ω) := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases h : I = ⊥
  · exact Or.inl h
  right
  obtain ⟨z,hz,hn⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr h)
  obtain ⟨c,hc⟩ := coordinates a b ω z
  have h' : ∃ ij, c ij ≠ 0 := by
    by_contra! h'
    apply hn
    rw [TwoSidedIdeal.mem_bot, ← hc]
    simp [h']
  obtain ⟨ij,hij⟩ := h'
  have hm := extract ha hb hw I c (by rwa [hc]) ij
  have hunit : IsUnit (c ij • word a b ω ij) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hij).map _).mul (word_unit ha hb ω ij)
  exact I.one_mem_iff.mp (hunit.val_inv_mul ▸ I.mul_mem_left (↑hunit.unit⁻¹) _ hm)

theorem central (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    Algebra.IsCentral F (Symbol a b ω) := by
  constructor
  intro z hz
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨c,hc⟩ := coordinates a b ω z
  rw [Fintype.sum_prod_type] at hc
  have row := fixed_component _ _ _ (distinct hb hw) _ (eigen_row a b ω c) 0 (by
    rw [hc, hz, mul_assoc, ← pow_succ', cubeY, ← Algebra.commutes, ← Algebra.smul_def]
    simp [weight])
  rw [hc] at row
  have col := fixed_component _ _ _ (distinct ha hw) _ (eigen_col a b ω c 0) 0 (by
    rw [← row, mul_assoc, ← hz (X a b ω), ← mul_assoc, ← pow_succ, cubeX, ← Algebra.smul_def]
    simp [weight])
  rw [row, col]
  simpa [word] using (Subalgebra.smul_mem (⊥ : Subalgebra F (Symbol a b ω)) (one_mem _) (c (0,0)))

end Cyclic
end CentralSimpleAlgebrasAndCubics
end
