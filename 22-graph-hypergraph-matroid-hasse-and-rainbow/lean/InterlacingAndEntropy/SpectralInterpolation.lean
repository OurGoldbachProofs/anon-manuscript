module

public import InterlacingAndEntropy.SpectralRayleigh
public import InterlacingAndEntropy.BooleanRestriction

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp


open InterlacingAndEntropy.Cube
open Function

variable {n d : ℕ}

/-- Real squarefree monomials on zero-one inputs. -/
def binaryTerm (s : Finset (Fin n)) (x : Q n) : ℝ := ∏ i ∈ s, if x i then 1 else 0

def interpolate (n : ℕ) : (Finset (Fin n) → ℝ) →ₗ[ℝ] Q n → ℝ where
  toFun c x := ∑ s, c s * binaryTerm s x
  map_add' c d := by ext; simp [add_mul, sum_add_distrib]
  map_smul' a c := by ext; simp [mul_assoc, mul_sum]

def binaryDeg (c : Finset (Fin n) → ℝ) := (univ.filter fun s => c s ≠ 0).sup card

def extract (e : Fin d ↪ Fin n) (g : Q n → ℝ) : ℝ :=
  ∑ x : Q d, (walsh univ x : ℝ) * g (embedFace e x)

theorem extract_missing (e : Fin d ↪ Fin n) (s : Finset (Fin n)) (i : Fin d) (hi : e i ∉ s) :
    extract e (binaryTerm s) = 0 := by
  let f := Involutive.toPerm (toggle i) (by intro x; simp [toggle])
  have hs (x : Q d) : binaryTerm s (embedFace e (f x)) = binaryTerm s (embedFace e x) := by
    apply prod_congr rfl
    intro j hj
    by_cases hex : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := hex
      have hne : k ≠ i := by rintro rfl; contradiction
      change (if embedFace e (toggle i x) (e k) then (1 : ℝ) else 0) = _
      simp [embedFace, e.injective.extend_apply, toggle, hne]
    · simp [embedFace, extend_apply' _ _ _ hex]
  have hw (x : Q d) : walsh univ (f x) = -walsh univ x :=
    (walsh_toggle univ x i).trans (ite_eq_left (mem_univ _))
  have h := Equiv.sum_comp f (fun x => (walsh univ x : ℝ) * binaryTerm s (embedFace e x))
  simp only [hw, hs, Int.cast_neg, neg_mul, sum_neg_distrib] at h
  unfold extract
  linarith only [h]

theorem extract_full (e : Fin d ↪ Fin n) :
    extract e (binaryTerm (univ.map e)) = (-1)^d := by
  let top : Q d := fun _ => true
  have hv (x : Q d) : binaryTerm (univ.map e) (embedFace e x) = if x = top then 1 else 0 := by
    simp only [binaryTerm, prod_map, embedFace, e.injective.extend_apply, prod_boole,
      mem_univ, forall_const, top, funext_iff]
  unfold extract
  simp only [hv, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  simp [top, walsh, signBit]

theorem extract_term (e : Fin d ↪ Fin n) (s : Finset (Fin n)) :
    extract e (binaryTerm s) = if s = univ.map e then (-1)^d else 0 := by
  by_cases he : s = univ.map e
  · rw [ite_eq_left he, he, extract_full]
  rw [ite_eq_right he]
  by_cases hs : s ⊆ univ.map e
  · obtain ⟨j, hj, hne⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    exact extract_missing e s i hne
  obtain ⟨j, hj, hne⟩ := not_subset.mp hs
  have hn : ¬∃ i, e i = j := by simpa using hne
  apply sum_eq_zero
  intro x _
  apply mul_eq_zero_of_right
  apply prod_eq_zero hj
  simp [embedFace, extend_apply' _ _ _ hn]

theorem extract_interpolate (e : Fin d ↪ Fin n) (c : Finset (Fin n) → ℝ) :
    extract e (interpolate n c) = c (univ.map e) * (-1)^d := by
  change (∑ x : Q d, (walsh univ x : ℝ) * ∑ s, c s * binaryTerm s (embedFace e x)) = _
  simp only [mul_sum]
  rw [sum_comm]
  have he (s) : ∑ x : Q d, (walsh univ x : ℝ) * (c s * binaryTerm s (embedFace e x)) =
      c s * extract e (binaryTerm s) := by
    rw [extract, mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  simp only [he, extract_term, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

theorem support_embedding (s : Finset (Fin n)) :
    ∃ e : Fin #s ↪ Fin n, univ.map e = s := by
  let e := s.equivFin.symm.toEmbedding.trans (Embedding.subtype (· ∈ s))
  refine ⟨e, ?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    exact (s.equivFin.symm j).property
  · intro hi
    exact mem_map.mpr ⟨s.equivFin ⟨i,hi⟩, mem_univ _, congrArg Subtype.val
      (s.equivFin.symm_apply_apply ⟨i,hi⟩)⟩

/-- Thus every real function on the cube has a unique multilinear expansion. -/
theorem interpolation_bijective (n : ℕ) : Bijective (interpolate n) := by
  have hi : Injective (interpolate n) := by
    intro c b h
    funext s
    obtain ⟨e, he⟩ := support_embedding s
    have ht := congrArg (extract e) h
    rw [extract_interpolate, extract_interpolate, he] at ht
    exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) ht
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Fintype.card_finset])).mp hi⟩

theorem extract_signed (b : Q n → Bool) (e : Fin d ↪ Fin n) :
    extract e (fun x => (signBit (b x) : ℝ)) = difference b e := by
  simp [extract, difference]

theorem signed_degree_eq (b : Q n → Bool) (c : Finset (Fin n) → ℝ)
    (h : interpolate n c = (fun x => (signBit (b x) : ℝ))) :
    degree b = binaryDeg c := by
  have hne {k : ℕ} (e : Fin k ↪ Fin n) : difference b e ≠ 0 ↔ c (univ.map e) ≠ 0 := by
    have hx := extract_interpolate e c
    rw [h, extract_signed] at hx
    rw [← Int.cast_ne_zero (α := ℝ), hx]
    simp
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    obtain ⟨e, he⟩ := (mem_filter.mp hd).2
    have hle : #(univ.map e) ≤ binaryDeg c :=
      le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, (hne e).mp he⟩)
    simpa using hle
  · apply Finset.sup_le
    intro s hs
    obtain ⟨e, he⟩ := support_embedding s
    have hle : #s ≤ n := by simpa using card_le_univ s
    have hd : difference b e ≠ 0 := (hne e).mpr (by rw [he]; exact (mem_filter.mp hs).2)
    exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), e, hd⟩)

def zeroOne (b : Bool) : ℝ := if b then 1 else 0

theorem zero_one_degree (b : Q n → Bool) (c : Finset (Fin n) → ℝ)
    (h : interpolate n c = fun x => zeroOne (b x)) :
    degree b = binaryDeg c := by
  let u : Finset (Fin n) → ℝ := fun s => if s = ∅ then 1 else 0
  have hu (x) : interpolate n u x = 1 := by
    change (∑ s, u s * binaryTerm s x) = _
    simp [u, ite_mul, binaryTerm]
  let d := u - (2 : ℝ) • c
  have hd : interpolate n d = fun x => (signBit (b x) : ℝ) := by
    funext x
    simp only [d, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, h]
    cases b x <;> norm_num [signBit, zeroOne]
  rw [signed_degree_eq b d hd]
  have he {s : Finset (Fin n)} (hs : s ≠ ∅) : d s ≠ 0 ↔ c s ≠ 0 := by
    simp [d,u,hs]
  apply le_antisymm <;> apply Finset.sup_le <;> intro s hs
  · by_cases h0 : s = ∅
    · simp [h0]
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, (he h0).mp (mem_filter.mp hs).2⟩)
  · by_cases h0 : s = ∅
    · simp [h0]
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, (he h0).mpr (mem_filter.mp hs).2⟩)

theorem multilinear_sensitivity (b : Q n → Bool) (c : Finset (Fin n) → ℝ)
    (h : ∀ x, ∑ s, c s * ∏ i ∈ s, zeroOne (x i) = zeroOne (b x)) :
    Real.sqrt (binaryDeg c) ≤ sensitivity b := by
  rw [← zero_one_degree b c (funext h)]
  exact boolean_sensitivity b

end InterlacingAndEntropy.Spectral
