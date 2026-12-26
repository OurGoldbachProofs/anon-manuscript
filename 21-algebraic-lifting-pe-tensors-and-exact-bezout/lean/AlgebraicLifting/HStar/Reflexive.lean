import AlgebraicLifting.HStar.Stanley

/-! Reflexive lattice polytopes in the integral half-space presentation of their polar. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Filter Topology

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

def pairing (u : ι → ℤ) (x : ι → ℝ) := ∑ i, (u i : ℝ) * x i

theorem pairing_smul (u : ι → ℤ) (r : ℝ) (x : ι → ℝ) :
    pairing u (r • x) = r * pairing u x := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Integral supporting inequalities at lattice distance one.
The normals can include redundant inequalities. -/
def Reflexive (P : Set (ι → ℝ)) : Prop :=
  IntegralHull P ∧ ∃ V : Finset (ι → ℤ), P = {x | ∀ u ∈ V, pairing u x ≤ 1}

variable {V : Finset (ι → ℤ)}

theorem strict_interior (he : P = {x | ∀ u ∈ V, pairing u x ≤ 1}) (x : ι → ℝ) :
    x ∈ interior P ↔ ∀ u ∈ V, pairing u x < 1 := by
  constructor
  · intro hx u hu
    have h : Tendsto (fun r : ℝ => r • x) (𝓝[>] 1) (𝓝 x) := by
      simpa using ((show Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
    obtain ⟨r,hr,hr'⟩ := ((h.eventually (mem_interior_iff_mem_nhds.mp hx)).and
      self_mem_nhdsWithin).exists
    rw [he] at hr
    have h' := hr u hu
    rw [pairing_smul] at h'
    change 1 < r at hr'
    exact lt_of_not_ge fun ha => hr'.not_ge
      ((le_mul_of_one_le_right (by linarith) ha).trans h')
  intro hx
  let F (u : ι → ℤ) := {y | pairing u y < 1}
  have ho : IsOpen (⋂ u ∈ V, F u) :=
    isOpen_biInter_finset fun u _ => isOpen_lt
      (show Continuous (pairing u) by unfold pairing; fun_prop) continuous_const
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds (Set.mem_iInter₂.mpr hx))
  rw [he]
  exact fun _ hy u hu => (Set.mem_iInter₂.mp hy u hu).le

theorem Reflexive.origin (hP : Reflexive P) : (0 : ι → ℝ) ∈ interior P := by
  obtain ⟨_,V,he⟩ := hP
  rw [strict_interior he]
  simp [pairing]

theorem scaled_inequalities (hc : IsCompact P) (he : P = {x | ∀ u ∈ V, pairing u x ≤ 1})
    (t : ℝ) (ht : 0 ≤ t) (x : ι → ℝ) :
    x ∈ t • P ↔ ∀ u ∈ V, pairing u x ≤ t := by
  constructor
  · rintro ⟨y,hy,rfl⟩ u hu
    rw [he] at hy
    rw [pairing_smul]
    exact mul_le_of_le_one_right ht (hy u hu)
  intro hx
  rcases ht.eq_or_lt with rfl | hp
  · have hz : (0 : ι → ℝ) ∈ P := by rw [he]; simp [pairing]
    suffices h : x = 0 by exact ⟨0,hz,by simp [h]⟩
    by_contra h
    obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
    have hC' : 0 ≤ C := (norm_nonneg _).trans (hC _ hz)
    let r := (C + 1) / ‖x‖
    have hr : 0 ≤ r := by unfold r; positivity
    have hm : r • x ∈ P := by
      rw [he]
      intro u hu
      rw [pairing_smul]
      exact (mul_nonpos_of_nonneg_of_nonpos hr (hx u hu)).trans zero_le_one
    have hh := hC _ hm
    rw [norm_smul,Real.norm_of_nonneg hr,show r = _ from rfl,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)] at hh
    linarith
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne',he]
  intro u hu
  rw [pairing_smul,← div_eq_inv_mul,div_le_iff₀ hp,one_mul]
  exact hx u hu

theorem Reflexive.shift (hP : Reflexive P) (t : ℕ) :
    count (interior P) (t + 1) = count P t := by
  obtain ⟨⟨W,hW,hP'⟩,V,he⟩ := hP
  have hc : IsCompact P := hP'.symm ▸ (hW.image embedZ).isCompact_convexHull ℝ
  have hm (z : ι → ℤ) :
      embedZ z ∈ ((↑(t + 1 : ℕ) : ℝ) • interior P) ↔ embedZ z ∈ (t : ℝ) • P := by
    have ht : 0 < (↑(t+1 : ℕ) : ℝ) := by positivity
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',strict_interior he,
      scaled_inequalities hc he _ (Nat.cast_nonneg _) _]
    apply forall_congr' fun u => forall_congr' fun _ => ?_
    rw [pairing_smul,← div_eq_inv_mul,div_lt_iff₀ ht,one_mul]
    have hi : pairing u (embedZ z) = ((∑ i, u i * z i : ℤ) : ℝ) := by
      simp [pairing,embedGrid]
    rw [hi]
    exact_mod_cast (show (∑ i, u i * z i : ℤ) < (t : ℤ) + 1 ↔ _ from Int.lt_add_one_iff)
  simp only [count,hm]

omit [Fintype ι] in
theorem shifted_palindrome {U : Set (ι → ℝ)} (h : Expansion P U) (hs : ∀ t : ℕ, count U (t + 1) = count P t)
    {i : ℕ} (hi : i ≤ dim P) :
    (hStar P).coeff i = (hStar P).coeff (dim P - i) := by
  have hh : openSeries U = PowerSeries.X * series P := by
    ext n
    cases n with
    | zero => simp [openSeries]
    | succ n => rw [openSeries,PowerSeries.coeff_mk,ite_eq_right (Nat.succ_ne_zero _),
        PowerSeries.coeff_succ_X_mul,series,PowerSeries.coeff_mk,hs]
  have he := h.reflection (i+1) (Nat.succ_le_succ hi)
  rw [hh,mul_assoc,h.closed,PowerSeries.coeff_succ_X_mul,Polynomial.coeff_coe,
    Nat.add_sub_add_right] at he
  exact he

/-- Hibi palindromicity in every dimension, including the singleton at the origin. -/
theorem hibi_palindrome (hP : Reflexive P) {i : ℕ} (hi : i ≤ dim P) :
    (hStar P).coeff i = (hStar P).coeff (dim P - i) :=
  shifted_palindrome (ambient hP.1 ⟨0,hP.origin⟩).1 hP.shift hi

end AlgebraicLifting.HStar
