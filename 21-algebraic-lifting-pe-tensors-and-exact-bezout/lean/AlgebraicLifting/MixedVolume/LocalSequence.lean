import Mathlib

/-!
# Regularity of local parameters

A list of generators of an ideal primary to the maximal ideal is regular
if its length does not exceed the depth. To start an induction, choose a
regular element by prime avoidance, then put it last by permutation.
-/
noncomputable section
namespace AlgebraicLifting.MixedVolume
open IsLocalRing RingTheory.Sequence
open scoped Pointwise

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Avoiding one extra ideal ensures a unit coefficient on the first generator. -/
theorem chooseRegularHead (x : R) (J : Ideal R)
    (h : ∃ z ∈ Ideal.span {x} ⊔ J, IsSMulRegular M z) :
    ∃ u : R, IsUnit u ∧ ∃ t ∈ J, IsSMulRegular M (x * u + t) := by
  classical
  obtain ⟨z,hz,hreg⟩ := h
  by_cases hx : x ∈ J
  · have hz' : z ∈ J := (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx) le_rfl) hz
    exact ⟨1, isUnit_one, z - x, J.sub_mem hz' hx, by simpa⟩
  let B := Ideal.span {x} * maximalIdeal R ⊔ J
  have hxB : x ∉ B := by
    intro he
    obtain ⟨v,hv,t,ht,he⟩ := Submodule.mem_sup.mp he
    obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
    have hu := (isUnit_or_isUnit_one_sub_self b).resolve_left
      (fun hu => notMem_maximalIdeal.mpr hu hb)
    apply hx
    rw [← J.unit_mul_mem_iff_mem hu, show (1-b)*x = t by linear_combination -he]
    exact ht
  have hf := associatedPrimes.finite R M
  have hp (p : Ideal R) (hm : p ∈ hf.toFinset) : p.IsPrime :=
    IsAssociatedPrime.isPrime (hf.mem_toFinset.mp hm)
  by_contra! hbad
  have hsub : (↑(Ideal.span {x} ⊔ J) : Set R) ⊆
      ↑B ∪ ↑B ∪ ⋃ p ∈ (↑hf.toFinset : Set (Ideal R)), (↑p : Set R) := by
    rw [hf.coe_toFinset, biUnion_associatedPrimes_eq_compl_regular]
    intro a ha
    obtain ⟨v,hv,t,ht,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hv
    by_cases hu : IsUnit u
    · exact Or.inr (hbad u hu t ht)
    · exact Or.inl (Or.inl (Submodule.mem_sup.mpr
        ⟨_, Ideal.mem_span_singleton_mul.mpr ⟨_, (mem_maximalIdeal u).mpr hu,rfl⟩, _,ht,rfl⟩))
  have hne : ¬ Ideal.span {x} ⊔ J ≤ B := fun h =>
    hxB (h (Submodule.mem_sup_left (Ideal.subset_span rfl)))
  obtain h | h | ⟨p,hp,hle⟩ :=
    (Ideal.subset_union_prime' (f := id) (a := B) (b := B) hp).mp hsub
  · exact hne h
  · exact hne h
  · have hh : z ∈ ⋃ p ∈ associatedPrimes R M, (↑p : Set R) :=
      Set.mem_biUnion (hf.mem_toFinset.mp hp) (hle hz)
    rw [biUnion_associatedPrimes_eq_compl_regular] at hh
    exact hh hreg

omit [IsNoetherianRing R] [Module.Finite R M] in
theorem depth_quotient_ge (n : ℕ) (h : (n : ℕ∞) + 1 ≤ depth (ModuleCat.of R M))
    {y : R} (hy : IsSMulRegular M y) :
    (n : ℕ∞) ≤ depth (ModuleCat.of R (QuotSMulTop y M)) := by
  have hs := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) hy
  refine le_trans ?_ (ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{0} (R ⧸ maximalIdeal R))) _ hs)
  change (n : ℕ∞) ≤ min (depth (ModuleCat.of R M)) (depth (ModuleCat.of R M) - 1)
  exact le_min (le_trans (le_self_add) h) (by simpa using tsub_le_tsub_right h 1)
omit [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M] in
theorem smul_on_quotient {J : Ideal R} {t : R} (ht : t ∈ J)
    (a : M ⧸ J • (⊤ : Submodule R M)) : t • a = 0 := by
  obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective _ a
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ht Submodule.mem_top)

variable [Nontrivial M]

theorem regular_of_regular_head (x u t : R) (l : List R) (ht : t ∈ Ideal.ofList l)
    (hm : ∀ a ∈ x :: l, a ∈ maximalIdeal R)
    (h : RingTheory.Sequence.IsRegular M ((x*u+t) :: l)) :
    RingTheory.Sequence.IsRegular M (x :: l) := by
  have happ (a : R) : List.Perm (a :: l) (l ++ [a]) :=
    List.perm_append_comm (l₁ := [a])
  apply isRegular_of_perm _ (happ x).symm
  apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M
    (fun r hr => hm r ((happ x).mem_iff.mpr hr))
  have h' := (isRegular_of_perm h (happ (x*u+t))).toIsWeaklyRegular
  rw [isWeaklyRegular_append_iff,isWeaklyRegular_singleton_iff] at h' ⊢
  refine ⟨h'.1, ?_⟩
  intro a b he
  apply h'.2
  change (x*u+t) • a = (x*u+t) • b
  rw [add_smul,add_smul,smul_on_quotient ht,smul_on_quotient ht,mul_comm x u,
    mul_smul,mul_smul, show x • a = x • b from he]

/-- The radical condition is expressed modulo the annihilator of the module. -/
theorem regular_of_depth (l : List R) (hm : ∀ a ∈ l, a ∈ maximalIdeal R)
    (hgen : ∀ a ∈ maximalIdeal R, ∃ k : ℕ, ∃ z ∈ Ideal.ofList l, ∀ m : M, a^k • m = z • m)
    (hd : (l.length : ℕ∞) ≤ depth (ModuleCat.of R M)) :
    RingTheory.Sequence.IsRegular M l := by
  induction l generalizing M with
  | nil => exact RingTheory.Sequence.IsRegular.nil _ _
  | cons x l ih =>
    rw [List.length_cons, Nat.cast_succ] at hd
    have hpos : 0 < depth (ModuleCat.of R M) := lt_of_lt_of_le (by positivity) hd
    rw [depth_eq_sSup_length_isRegular,lt_sSup_iff] at hpos
    obtain ⟨_,⟨rs,reg,hmem,rfl⟩,hlen⟩ := hpos
    cases rs with
    | nil => simp at hlen
    | cons a rs =>
      obtain ⟨k,z,hz,hact⟩ := hgen a (hmem _ List.mem_cons_self)
      rw [Ideal.ofList_cons] at hz
      have hreg : IsSMulRegular M z := by
        intro b c he
        apply ((isRegular_cons_iff _ _ _).mp reg).1.pow k
        change a^k • b = a^k • c
        rw [hact,hact]; exact he
      obtain ⟨u,hu,t,ht,hy⟩ := chooseRegularHead _ _ ⟨z,hz,hreg⟩
      let y := x*u+t
      have hj : Ideal.ofList l ≤ maximalIdeal R :=
        Ideal.span_le.mpr fun _ h => hm _ (List.mem_cons_of_mem _ h)
      have hym : y ∈ maximalIdeal R := (maximalIdeal R).add_mem
        ((maximalIdeal R).mul_mem_right _ (hm x List.mem_cons_self)) (hj ht)
      have _ := nontrivial_quotSMulTop_of_mem_maximalIdeal M hym
      refine regular_of_regular_head x u t l ht hm ((isRegular_cons_iff _ _ _).mpr
        ⟨hy, ih (M := QuotSMulTop y M) (fun b hb => hm _ (List.mem_cons_of_mem _ hb))
          ?_ (depth_quotient_ge _ hd hy)⟩)
      intro b hb
      obtain ⟨k,z,hz,he⟩ := hgen b hb
      rw [Ideal.ofList_cons] at hz
      obtain ⟨v,hv,r,hr,rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
      obtain ⟨d,hdc⟩ := (hu.dvd : u ∣ c)
      refine ⟨k,r-t*d,(Ideal.ofList l).sub_mem hr ((Ideal.ofList l).mul_mem_right _ ht),?_⟩
      intro m
      obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective _ m
      rw [← map_smul,← map_smul,he,← sub_eq_zero,← map_sub,← sub_smul,
        show x*c+r-(r-t*d) = y*d by unfold y; rw [hdc]; ring,mul_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_,Submodule.mem_top,rfl⟩)

end AlgebraicLifting.MixedVolume
