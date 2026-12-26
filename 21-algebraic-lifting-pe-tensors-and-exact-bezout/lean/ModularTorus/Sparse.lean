import ModularTorus.Product

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ModularTorus
open Finset
open scoped Classical

variable {G Q I S : Type} [CommGroup Q] [Fintype Q] [Fintype S]

/-- In a quotient of size three the two nonprincipal characters are conjugate.
Each therefore has exactly half of the nonprincipal second moment. -/
theorem ternary_peak (y : S → Q) (hq : Fintype.card Q = 3)
    (b : ℕ) (hb : 0 < b) (hy : ∀ c, load y c ≤ b)
    (χ : Dual Q) (hc : χ ≠ 0) :
    2 * ‖wave y χ‖ ^ 2 ≤ budget 3 (Fintype.card S) b := by
  have h3 : Fintype.card (Dual Q) = 3 := by
    rw [AddChar.card_eq, Fintype.card_additive, hq]
  have hn : χ ≠ -χ := by
    intro he
    have e := card_nsmul_eq_zero (x := χ)
    rw [h3, show 3 = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul,
      neg_eq_iff_add_eq_zero.mp he.symm, zero_add] at e
    exact hc e
  have hp : (univ : Finset (Dual Q)).erase 0 = {χ, -χ} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hc]
    · rw [card_erase_of_mem (mem_univ _), card_pair hn, card_univ, h3]
  have he : wave y (-χ) = (starRingEnd ℂ) (wave y χ) := by
    simp only [wave, AddChar.neg_apply, AddChar.map_neg_eq_conj, map_sum]
  have h := remainder_energy y b hb hy
  rw [hp, sum_pair hn, he, Complex.norm_conj, hq, ← two_mul] at h
  exact h

/-- Removing a common floor from all coset loads preserves every
nonprincipal Fourier coefficient. -/
theorem floor_peak (y : S → Q) (a : ℕ) (ha : ∀ c, a ≤ load y c)
    (χ : Dual Q) (hc : χ ≠ 0) :
    ‖wave y χ‖ ≤ ((Fintype.card S - Fintype.card Q * a : ℕ) : ℝ) := by
  have e : coeff (fun c => load y c - a) χ = wave y χ := by
    rw [regroup]
    simp only [coeff, Nat.cast_sub (ha _), sub_mul, sum_sub_distrib, ← mul_sum, orthog χ hc,
      mul_zero, sub_zero]
  have ht : ∑ c, (load y c - a) = Fintype.card S - Fintype.card Q * a := by
    rw [sum_tsub_distrib _ (fun c _ => ha c), total]
    simp
  rw [← e, ← ht, Nat.cast_sum]
  unfold coeff
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  simp [χ.norm_apply]

variable [CommGroup G] [Fintype G]

/-- A weighted cover of the nonzero spectrum by quotient bands. Each band
is charged only for its excess over the common squared-norm threshold A. -/
theorem fractional_fourth [Fintype I] [DecidableEq G] (x : S → G)
    (hx : Function.Injective x) (T : I → G →* G) (b : I → ℕ) (hb : ∀ i, 0 < b i)
    (h : ∀ i c, load (label x (T i)) c ≤ b i) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hc : ∀ χ : Dual G, χ ≠ 0 → 1 ≤ ∑ i, if χ ∈ band (T i) then w i else 0)
    (hp : ∀ i χ, χ ∈ band (T i) → ‖wave x χ‖ ^ 2 ≤ A + L i) :
    (Fintype.card G : ℝ) * mulEnergy x ≤ (Fintype.card S : ℝ) ^ 4 +
      A * ((Fintype.card S : ℝ) * ((Fintype.card G : ℝ) - Fintype.card S)) +
      ∑ i, w i * L i * budget (index (T i)) (Fintype.card S) (b i) := by
  let U := (univ : Finset (Dual G)).erase 0
  have hχ (χ : Dual G) (h0 : χ ≠ 0) :
      ‖wave x χ‖ ^ 4 - A * ‖wave x χ‖ ^ 2 ≤
      ∑ i, if χ ∈ band (T i) then w i * L i * ‖wave x χ‖ ^ 2 else 0 := by
    let u := ‖wave x χ‖ ^ 2
    have e : u - A ≤ ∑ i, if χ ∈ band (T i) then w i * L i else 0 := by
      by_cases hpos : 0 ≤ u - A
      · have hh := mul_le_mul_of_nonneg_right (hc χ h0) hpos
        rw [one_mul, sum_mul] at hh
        refine hh.trans (sum_le_sum fun i _ => ?_)
        by_cases hi : χ ∈ band (T i)
        · rw [ite_eq_left hi, ite_eq_left hi]
          exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hp i χ hi)) (hw _)
        · simp [hi]
      exact (le_of_not_ge hpos).trans (sum_nonneg fun i _ =>
        ite_nonneg (mul_nonneg (hw _) (hL _)) le_rfl)
    have hh := mul_le_mul_of_nonneg_right e (sq_nonneg ‖wave x χ‖)
    simp only [u, sub_mul, sum_mul, ite_mul, zero_mul, ← pow_add] at hh
    exact hh
  have hv : ∑ χ ∈ U, (‖wave x χ‖ ^ 4 - A * ‖wave x χ‖ ^ 2) ≤
      ∑ i, w i * L i * budget (index (T i)) (Fintype.card S) (b i) := by
    refine le_trans (sum_le_sum fun χ h0 => hχ χ (mem_erase.mp h0).1) ?_
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_ite_mem, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _) (hL _))
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun χ _ _ => sq_nonneg _).trans (corrected_band x _ (hb i) (h i))
  unfold U at hv
  rw [sum_sub_distrib, ← mul_sum, fullMoment x hx] at hv
  rw [fourth_moment]
  linarith only [hv]

omit [Fintype G] in
theorem singleton_diagonal (x : S → G) (g : G) (h : load (products x) g = 1) :
    1 ≤ load (fun i => x i * x i) g := by
  obtain ⟨p,hp⟩ := Fintype.card_eq_one_iff.mp h
  let q : {i // products x i = g} :=
    ⟨(p.val.2, p.val.1), (mul_comm _ _).trans p.property⟩
  have he : p.val.2 = p.val.1 := congrArg (fun z => z.val.1) (hp q)
  have hg : x p.val.1 * x p.val.1 = g := by
    simpa only [products, he] using p.property
  exact Fintype.card_pos_iff.mpr ⟨⟨p.val.1, hg⟩⟩

/-- The second moment detects all losses from the maximum possible number
of unordered products. No torsion condition or injectivity is required. -/
theorem product_defect [DecidableEq G] (x : S → G) :
    2 * (Fintype.card S) ^ 2 ≤ mulEnergy x + Fintype.card S ∧
    5 * (Fintype.card S) ^ 2 ≤
      2 * mulEnergy x + Fintype.card S + 2 * #(univ.image (products x)) := by
  let U := univ.image (products x)
  let f := load (products x)
  let d := load (fun i => x i * x i)
  have h (g : G) : (2 * f g ≤ f g ^ 2 + d g) ∧
      (5 * f g ≤ 2 * f g ^ 2 + d g + 2 * (if g ∈ U then 1 else 0)) := by
    by_cases hg : g ∈ U
    · rw [ite_eq_left hg]
      rcases lt_or_ge (f g) 3 with h | h
      · interval_cases hf : f g
        · simp
        · have e : 1 ≤ d g := singleton_diagonal x g hf
          omega
        · omega
      · have e := Nat.mul_le_mul_right (f g) h
        rw [← sq] at e
        omega
    · have e : f g = 0 := empty_load _ _ fun i hi => hg (mem_image.mpr ⟨i, mem_univ _, hi⟩)
      simp [e]
  have h₁ := sum_le_sum (s := univ) fun g _ => (h g).1
  have h₂ := sum_le_sum (s := univ) fun g _ => (h g).2
  have hu : ∑ g, (if g ∈ U then 1 else 0 : ℕ) = #U := by
    rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
  simp only [sum_add_distrib, ← mul_sum, hu, f, d, total, Fintype.card_prod] at h₁ h₂
  rw [sq]
  exact ⟨h₁,h₂⟩


omit [Fintype G] in
theorem unordered_bound [DecidableEq G] (x : S → G) :
    #(univ.image (products x)) ≤ (Fintype.card S + 1).choose 2 := by
  let f := Sym2.lift (α := S) (β := G) ⟨fun a b => x a * x b, fun a b => mul_comm _ _⟩
  have h : univ.image (products x) ⊆ univ.image f := by
    intro g hg
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨Sym2.mk a b, mem_univ _, Sym2.lift_mk _ _ _⟩
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_univ, Sym2.card]))

/-- Five points in a group of order nine. A fractional cover of total
weight at most four by index-three quotients forces a triple in some fiber. -/
theorem five_force_three [Fintype I] [DecidableEq G] (x : S → G)
    (hx : Function.Injective x) (hs : Fintype.card S = 5) (hg : Fintype.card G = 9)
    (T : I → G →* G) (hi : ∀ i, index (T i) = 3)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ 4)
    (hc : ∀ χ : Dual G, χ ≠ 0 → 1 ≤ ∑ i, if χ ∈ band (T i) then w i else 0) :
    ∃ i c, 3 ≤ load (label x (T i)) c := by
  by_contra! he
  have hm := fractional_cover x hx T (fun _ => 2) (fun _ => by decide)
    (fun i c => Nat.le_of_lt_succ (he i c)) w hw 1 hc
  simp only [hs, hg, hi, ← sum_mul] at hm
  norm_num [budget, loss] at hm
  linarith only [ht, hm]

end ModularTorus
