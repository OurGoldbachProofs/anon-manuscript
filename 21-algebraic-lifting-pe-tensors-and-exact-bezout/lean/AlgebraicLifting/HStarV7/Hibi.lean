import AlgebraicLifting.HStarV7.Polar

/-! Reflexivity, palindromicity and the Gorenstein index. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise


open LogConcave.Fan Filter Topology

variable {n : ℕ} {P : Set (V n)} {c s : ℕ}

/-- A lattice vector with height strictly between zero and one at a polar
vertex would give a point in the open dilation missing the preceding one. -/
theorem no_fraction (hp : IntegralHull P) (h0 : 0 ∈ interior P)
    (hs : ∀ t : ℕ, count (interior P) (t+1) = count P t)
    {u : V n} (hu : u ∈ (polar P).extremePoints ℝ) (x : Fin (n+1) → ℤ)
    (hx : dot u (embedZ x) < 1) : dot u (embedZ x) ≤ 0 := by
  classical
  obtain ⟨k,z,hk,he⟩ := exposing_sum hp hu
  let _ := (finite_extremes hp).fintype
  have h : ∀ᶠ a : ℕ in atTop, ∀ v : (polar P).extremePoints ℝ,
      (a : ℝ) * dot v.val (embedZ z) + dot v.val (embedZ x) < (a : ℝ) * k + 1 := by
    rw [eventually_all]
    intro v
    by_cases h' : v.val = u
    · exact Eventually.of_forall fun _ => by rw [h',hk]; linarith
    have hpos := sub_pos.mpr (he v.val v.property.1 h')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((dot v.val (embedZ x)-1)/((k:ℝ) - dot v.val (embedZ z))))] with a ha
    linarith [(div_lt_iff₀ hpos).mp ha]
  obtain ⟨a,ha⟩ := h.exists
  have he' : embedZ (a • z + x) = (a : ℝ) • embedZ z + embedZ x := by
    ext i
    simp [embedGrid,nsmul_eq_mul]
  have hm : embedZ (a • z + x) ∈ (↑(a*k+1 : ℕ) : ℝ) • interior P := by
    have ht : 0 < (↑(a*k+1 : ℕ) : ℝ) := by positivity
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',he']
    apply interior_of_strict hp h0
    intro v hv
    rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ ht,mul_one,map_add,map_smul,smul_eq_mul,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    exact ha ⟨v,hv⟩
  obtain ⟨y,hy,hy'⟩ := Set.mem_smul_set.mp (unit_interior hp h0 hs _ hm)
  have hb := congrArg (dot u) hy'
  rw [he',map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul,hk,Nat.cast_mul] at hb
  linarith [mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (a : ℝ)*k) (hu.1 _ hy)]

/-- The exact dual equation. The second conclusion is a Bézout certificate
for the primitivity of its integer coefficients. -/
theorem primitive_normal (hp : IntegralHull P) (h0 : 0 ∈ interior P)
    (hs : ∀ t : ℕ, count (interior P) (t+1) = count P t)
    {u : V n} (hu : u ∈ (polar P).extremePoints ℝ) :
    ∃ w : Fin (n+1) → ℤ, embedZ w = u ∧ ∃ z : Fin (n+1) → ℤ,
      embedZ z ∈ P ∧ ∑ i, w i * z i = 1 := by
  obtain ⟨z,hz,h⟩ := contact hp hu
  let w := fun i => ⌊u i⌋
  have hw : embedZ w = u := by
    funext i
    let x : Fin (n+1) → ℤ := Pi.single i 1 - w i • z
    have he : embedZ x = Pi.single i 1 - (w i : ℝ) • embedZ z := by
      ext j
      simp [x,embedGrid,Pi.single_apply,zsmul_eq_mul]
    have hi : dot u (embedZ x) = Int.fract (u i) := by
      rw [he,map_sub,map_smul,smul_eq_mul,h,mul_one]
      change u ⬝ᵥ Pi.single i (1 : ℝ) - _ = _
      rw [dotProduct_single_one]
      rfl
    have hl := no_fraction hp h0 hs hu x (hi.trans_lt (Int.fract_lt_one _))
    rw [hi] at hl
    exact (sub_eq_zero.mp (le_antisymm hl (Int.fract_nonneg _))).symm
  refine ⟨w,hw,z,hz,?_⟩
  rw [← hw] at h
  change ∑ i, (w i : ℝ) * (z i : ℝ) = 1 at h
  exact_mod_cast h

theorem reflexive_of_shift (hp : IntegralHull P) (h0 : 0 ∈ interior P)
    (hs : ∀ t : ℕ, count (interior P) (t+1) = count P t) : Reflexive P := by
  classical
  let T := (polar P).extremePoints ℝ
  let _ := (finite_extremes hp).fintype
  choose w hw _ using fun u : T => primitive_normal hp h0 hs u.property
  refine ⟨hp,(Set.finite_range w).toFinset,?_⟩
  ext x
  rw [extreme_inequalities hp h0]
  constructor
  · intro hx v hv
    obtain ⟨u,rfl⟩ := (Set.Finite.mem_toFinset _).mp hv
    change dot (embedZ (w u)) x ≤ 1
    rw [hw]
    exact hx u.val u.property
  intro hx v hv
  let u : T := ⟨v,hv⟩
  rw [show v = embedZ (w u) from (hw u).symm]
  exact hx (w u) ((Set.Finite.mem_toFinset _).mpr ⟨u,rfl⟩)

theorem count_one_of_shift (hi : (interior P).Nonempty)
    (hs : ∀ t : ℕ, count (interior P) (t+c) = count P t) :
    count (interior P) c = 1 := by
  simpa only [zero_add,count_zero (hi.mono interior_subset)] using hs 0

/-- The Gorenstein criterion for arbitrary positive index. The condition on
the degree excludes dropping high terms before testing symmetry. -/
theorem gorenstein_iff (hp : IntegralHull P) (hi : (interior P).Nonempty)
    (hc : 0 < c) (hd : s + c = dim P + 1) :
    Palindrome (hStar P) s ↔ ∃ o : Fin (n+1) → ℤ, Reflexive (centered P c o) := by
  rw [palindrome_iff_series hp hi hd,shifted_counts hc]
  constructor
  · rintro ⟨_,hs⟩
    obtain ⟨⟨o,ho⟩⟩ := (Nat.card_eq_one_iff_unique.mp (count_one_of_shift hi hs)).2
    exact ⟨o,reflexive_of_shift (centered_hull hp c o) ((centered_zero hc o).mpr ho)
      ((centered_shift hi hc o).mpr fun t => hs (t*c))⟩
  rintro ⟨o,ho⟩
  have hs := shift_stride hp hi hc ((centered_shift hi hc o).mp ho.shift)
  exact ⟨earlier_empty hp hi (count_one_of_shift hi hs),hs⟩

theorem gorenstein_unique (hp : IntegralHull P) (hi : (interior P).Nonempty)
    (hc : 0 < c) (hd : s + c = dim P + 1) (h : Palindrome (hStar P) s) :
    (hStar P).natDegree = s ∧
    ∃! o : Fin (n+1) → ℤ, embedZ o ∈ (c : ℝ) • interior P := by
  have htop := h.2 0 (Nat.zero_le _)
  rw [HStar.coeff_zero hp (hi.mono interior_subset),Nat.sub_zero] at htop
  have h' := count_one_of_shift hi ((shifted_counts hc).mp
    ((palindrome_iff_series hp hi hd).mp h)).2
  obtain ⟨hss,⟨⟨o,ho⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp h'
  exact ⟨le_antisymm h.1 (le_natDegree_of_ne_zero (htop ▸ one_ne_zero)),o,ho,
    fun z hz => congrArg Subtype.val (hss.elim ⟨z,hz⟩ ⟨o,ho⟩)⟩

/-- Hibi's equivalence holds without assuming in advance that there is
any interior lattice point. -/
theorem hibi_reflexive_iff (hp : IntegralHull P) (hi : (interior P).Nonempty) :
    (∀ i ≤ n+1, (hStar P).coeff i = (hStar P).coeff (n+1-i)) ↔
    ∃ o : Fin (n+1) → ℤ, Reflexive ((fun x => x - embedZ o) '' P) := by
  have hv : Convex ℝ P := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
  have hd := full_dim hv hi
  rw [Fintype.card_fin] at hd
  have e := gorenstein_iff hp hi Nat.one_pos (congrArg (· + 1) hd.symm)
  simpa only [Palindrome,hd ▸ HStar.degree P,true_and,centered,Nat.cast_one,one_smul] using e

theorem hibi_unique_center (hp : IntegralHull P) (hi : (interior P).Nonempty)
    (h : ∀ i ≤ dim P, (hStar P).coeff i = (hStar P).coeff (dim P-i)) :
    ∃! o : Fin (n+1) → ℤ, embedZ o ∈ interior P := by
  simpa using (gorenstein_unique hp hi Nat.one_pos rfl ⟨HStar.degree P,h⟩).2

end AlgebraicLifting.HStarV7
