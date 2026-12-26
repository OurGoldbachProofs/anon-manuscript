import AlgebraicLifting.StapledonAll.Difference
import AlgebraicLifting.HStarV7.Unscaled

/-! The corrected decomposition at the intrinsic codegree. The lower
bound on the second summand needs the codegree-one condition. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical


structure Pair (d s l : ℕ) (h a b : ℝ[X]) : Prop where
  indices : s + l = d + 1
  pos : 0 < l
  degree : h.natDegree = s
  split : uniform l * h = a + X^l * b
  symmetricA : Palindrome a d
  symmetricB : Palindrome b (s-1)
  constant : s = 0 → b = 0
  naturalA : NaturalCoeffs a
  naturalB : NaturalCoeffs b
  first : a.coeff 0 = 1
  second : 1 ≤ d → 1 ≤ a.coeff 1
  minA : ∀ i, 1 ≤ i → i < d → a.coeff 1 ≤ a.coeff i
  minB : l = 1 → ∀ i, i < s → b.coeff 0 ≤ b.coeff i
  reversal : Backward d h a
  discrepancy : ∀ i ≤ s, ((X-1)*b).coeff i = h.coeff i - h.coeff (s-i)

section
variable {d s l : ℕ} {h a b : ℝ[X]}

theorem of_one (H : StapledonPair d h a b) (hd : h.natDegree = d) :
    Pair d d 1 h a b := by
  have he : uniform 1 * h = a + X^1 * b := by simpa [uniform] using H.split
  have ht (j : ℕ) (hj : d ≤ j) : b.coeff j = 0 := by
    have e := H.forward j
    rw [coeff_eq_zero_of_natDegree_lt (show h.natDegree < j+1 by omega),
      coeff_eq_zero_of_natDegree_lt (H.symmetricA.1.trans_lt (by omega)),zero_add] at e
    exact e.symm
  have hr : Backward d h a := by
    intro i hi
    rcases i with _|i
    · rw [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul_zero,Nat.sub_zero,
        coeff_eq_zero_of_natDegree_lt (show h.natDegree < d+1 by omega),H.split,
        coeff_add,coeff_X_mul_zero]
      ring
    rw [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul,Nat.add_sub_add_right,H.forward]
    by_cases h' : i < d
    · rw [H.backward h']; ring
    rw [show i = d by omega,Nat.sub_self,ht _ le_rfl,←show a.coeff 0 = a.coeff d by simpa using H.symmetricA.2 0 (Nat.zero_le _)]
    rw [H.split,coeff_add,coeff_X_mul_zero]
    ring
  obtain ⟨_,h₀,hf⟩ := second_part hr hd.le H.symmetricA.1 rfl one_pos he
  exact ⟨rfl,one_pos,hd,he,H.symmetricA,H.symmetricB,h₀,H.naturalA,H.naturalB,
    H.first,H.second,H.minA,fun _ => H.minB,hr,hf⟩

end

section
variable {d l : ℕ} {P : Set (Fin d → ℝ)}

theorem of_hollow (hp : IntegralHull P) (hf : (interior P).Nonempty)
    (hi : count (interior P) 1 = 0) (hl : 1 < l) (hs : (hStar P).natDegree + l = d+1) :
    ∃ a b, Pair d (hStar P).natDegree l (hStar P) a b := by
  have hc : Convex ℝ P := by obtain ⟨V,hv,rfl⟩ := hp; exact convex_convexHull _ _
  have hd : dim P = d := (full_dim hc hf).trans (Fintype.card_fin _)
  have hne := hf.mono interior_subset
  have h₀ := HStar.coeff_zero hp hne
  have h₁ := HStar.coeff_one hp hne
  rw [hd] at h₁
  have h₂ := HStar.stanley hp hne 1
  have hg := HStar.degree P
  rw [hd] at hg
  have hpos : 0 < l := by omega
  obtain ⟨D⟩ := Cover.exists_cover hp hf hi hpos (by omega)
  obtain ⟨a,t,he,ha,ht,hr,hu⟩ := D.pair_series hp hf (by omega)
  have H : Backward d (hStar P) a := by
    intro i hi'
    have e := (ambient hp hf).1.reflection
    rw [hd] at e
    rw [←Polynomial.coeff_coe,hu,e i hi']
  obtain ⟨b,hb⟩ := zero_factor (l := l) (fun _ h => H.zero_window le_rfl hs he h)
  have hA : a.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i h
    have e := coeff_eq_zero_of_natDegree_lt ((uniform_bound le_rfl hs hpos).trans_lt h)
    rw [he,coeff_add] at e
    linarith [ha.nonneg i,ht.nonneg i]
  have ha₀ := H.origin hg h₀
  have ha₁ : a.coeff 1 = (hStar P).coeff 1 + 1 := by
    have e := H.balance (Nat.zero_le _)
    rw [Nat.sub_zero,coeff_eq_zero_of_natDegree_lt (by omega : (hStar P).natDegree < d)] at e
    linarith
  rw [hb] at he
  obtain ⟨hB,hzero,hf'⟩ := second_part H le_rfl hA hs hpos he
  refine ⟨a,b,hs,hpos,rfl,he,H.symmetry hg hA h₀,hB,hzero,ha,?_,ha₀,
    fun _ => by linarith,?_,fun hl' => (hl.ne hl'.symm).elim,H,hf'⟩
  · intro i
    obtain ⟨n,hn⟩ := ht (i+l)
    rw [hb,coeff_X_pow_mul] at hn
    exact ⟨n,hn⟩
  intro i hi' hu'
  linarith only [ha₁,h₁,hr i hi' hu']

end

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

theorem decompose (hp : IntegralHull P) (hn : P.Nonempty) :
    ∃ a b, Pair (dim P) (hStar P).natDegree (dim P+1-(hStar P).natDegree) (hStar P) a b := by
  let l := dim P+1-(hStar P).natDegree
  have hd := HStar.degree P
  have hl : 0 < l := by unfold l; omega
  rcases (show 1 ≤ l from hl).eq_or_lt with he|he
  · have hi := (codegree_one_iff hp hn).mp he.symm
    obtain ⟨a,b,H⟩ := stapledon_decomposition hp hi
    have e : (hStar P).natDegree = dim P := by unfold l at he; omega
    rw [show dim P+1-(hStar P).natDegree = 1 from he.symm,e]
    exact ⟨a,b,of_one H e⟩
  have hi : count (intrinsicInterior ℝ P) 1 = 0 := by
    by_contra h
    exact he.ne ((codegree_one_iff hp hn).mpr (Nat.pos_of_ne_zero h)).symm
  obtain ⟨Q,hq,hf,eq,ht⟩ := tile_chart hp hn
  rw [ht 1 one_pos] at hi
  have hs : (hStar Q).natDegree + l = dim P+1 := by rw [←eq]; unfold l; omega
  change ∃ a b, Pair (dim P) (hStar P).natDegree l (hStar P) a b
  rw [eq]
  exact of_hollow hq hf hi he hs

/-- The two components over ℕ, including hollow polytopes and dimension zero. -/
theorem stapledon_all (hp : IntegralHull P) (hn : P.Nonempty) :
    let s := (hStar P).natDegree
    let l := dim P + 1 - s
    ∃ a b : ℕ[X], Pair (dim P) s l (hStar P)
      (a.map (Nat.castRingHom ℝ)) (b.map (Nat.castRingHom ℝ)) := by
  obtain ⟨a,b,H⟩ := decompose hp hn
  obtain ⟨A,hA⟩ := StapledonPair.as_natural H.naturalA
  obtain ⟨B,hB⟩ := StapledonPair.as_natural H.naturalB
  exact ⟨A,B,by rw [hA,hB]; exact H⟩

end AlgebraicLifting.StapledonAll
