import AlgebraicLifting.EffectiveNS.BiResultant

/-! A nonvanishing specialization and primeness over the integer coefficient ring. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

variable {d : Degrees} {K : Type} [Field K]

/-- A characteristic-independent specialization with no common point. -/
def opposite (d : Degrees) (K : Type) [Field K] (a : Index d) : K :=
  if a.1 = 0 then (if a.2 = 0 then 1 else 0)
  else if a.1 = 1 then (if a.2 = (Fin.last _, Fin.last _) then 1 else 0)
  else (if a.2 = (0, Fin.last _) then 1 else 0) + (if a.2 = (Fin.last _,0) then 1 else 0)

theorem opposite_no_point (hd : ∀ i j, 0 < d i j)
    {x : Coord → K} (hx : Admissible x) (hz : ∀ i, value (opposite d K) i x = 0) : False := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have hs (i : Fin 3) (k : Slot d i) :
      (∑ e, (if e = k then 1 else 0) * term d i e x) = term d i k x := by
    rw [Fintype.sum_eq_single k]
    · simp
    intro b hb
    simp [hb]
  change (∑ e, (if e = 0 then 1 else 0) * term d 0 e x) = 0 at h0
  change (∑ e, (if e = (Fin.last _,Fin.last _) then 1 else 0) * term d 1 e x) = 0 at h1
  change (∑ e, ((if e = (0,Fin.last _) then 1 else 0) +
    (if e = (Fin.last _,0) then 1 else 0)) * term d 2 e x) = 0 at h2
  rw [hs] at h0 h1
  simp only [add_mul,sum_add_distrib,hs] at h2
  simp [term] at h0 h1 h2
  have hn (j) (hl : x (.inl j) = 0) (hr : x (.inr j) = 0) : False := by
    obtain ⟨i,hi,he⟩ := hx j
    cases i with
    | inl k => exact he ((show k = j from hi) ▸ hl)
    | inr k => exact he ((show k = j from hi) ▸ hr)
  rcases h0 with h|h <;> rcases h1 with g|g
  · exact hn _ (h.1) (g.1)
  · have he := h.1
    have hf := g.1
    simp [he,hf,zero_pow (hd 2 0).ne',show x (.inr 0) ≠ 0 from hn _ he,
      show x (.inl 1) ≠ 0 from fun h => hn _ h hf] at h2
  · have he := h.1
    have hf := g.1
    simp [he,hf,zero_pow (hd 2 0).ne',show x (.inr 1) ≠ 0 from hn _ he,
      show x (.inl 0) ≠ 0 from fun h => hn _ h hf] at h2
  exact hn _ (h.1) (g.1)

theorem opposite_nonzero [IsAlgClosed K] (hd : ∀ i j, 0 < d i j) :
    spec (opposite d K) (resultant d (meets_of_pos hd)) ≠ 0 := by
  intro h
  obtain ⟨x,hx,hz⟩ := (resultant_iff _ _).mp h
  exact opposite_no_point hd hx hz

theorem resultant_prime (hd : ∀ i j, 0 < d i j) :
    Prime (resultant d (meets_of_pos hd)) := by
  refine ⟨?_,?_,fun a b => ?_⟩
  · intro h
    have hn := opposite_nonzero (K := AlgebraicClosure ℚ) hd
    rw [h,map_zero] at hn
    exact hn rfl
  · intro h
    exact (h.map (incidence d)).ne_zero (incidence_resultant _)
  simp only [← resultant_dvd,map_mul,mul_eq_zero,imp_self]

end AlgebraicLifting.EffectiveNS.Biprojective
