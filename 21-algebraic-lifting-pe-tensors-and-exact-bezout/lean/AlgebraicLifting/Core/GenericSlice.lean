import Mathlib

/-! Generic linear combinations and transcendence degree.
One coefficient can be recovered from each active equation over the
coordinate field. Comparing the two transcendence degree towers then
forces the point to be algebraic over the parameter field. -/

noncomputable section
namespace AlgebraicLifting.Core
open IntermediateField

theorem genericFamily (K I : Type) [Field K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (c : I → L),
      AlgebraicIndependent K c ∧ adjoin K (Set.range c) = ⊤ := by
  let P := MvPolynomial I K
  let L := FractionRing P
  let f := IsScalarTower.toAlgHom K P L
  let c : I → L := f ∘ MvPolynomial.X
  refine ⟨L, inferInstance, inferInstance, c, ?_, ?_⟩
  · exact (MvPolynomial.algebraicIndependent_X I K).map' (f := f)
      (IsFractionRing.injective P L)
  let T := adjoin K (Set.range c)
  have hin (p : MvPolynomial I K) : f p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, f.commutes]
      exact T.algebraMap_mem a
    | add _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | mul_X p i hp =>
      rw [map_mul]
      exact T.mul_mem hp (subset_adjoin K (Set.range c) (Set.mem_range_self i))
  apply top_unique
  intro x _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective P x
  exact T.div_mem (hin p) (hin q)

theorem generated_trdeg_le {I K E : Type} [Field K] [Field E] [Algebra K E]
    [Fintype I] (y : I → E) (hy : adjoin K (Set.range y) = ⊤) :
    Algebra.trdeg K E ≤ Fintype.card I := by
  have halg : Algebra.IsAlgebraic (adjoin K (Set.range y)) E := by
    rw [hy]
    infer_instance
  have := isAlgebraic_adjoin_iff_top.mp halg
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range y)).trans
    (Cardinal.mk_range_le.trans (Cardinal.mk_fintype I).le)

theorem recover_row {K E D : Type} [Field K] [Field E] [Algebra K E] [Fintype D]
    (T : IntermediateField K E) (a b : D → E) (i : D) (hi : a i ≠ 0)
    (ha : ∀ d, a d ∈ T) (hb : ∀ d, d ≠ i → b d ∈ T)
    (he : ∑ d, b d * a d = 0) : b i ∈ T := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
  have hbi := (div_eq_iff hi).mpr (eq_neg_of_add_eq_zero_left he).symm
  rw [← hbi]
  refine T.div_mem (T.neg_mem (T.sum_mem ?_)) (ha i)
  exact fun d hd => T.mul_mem (hb d (Finset.mem_erase.mp hd).1) (ha d)

theorem generated_tower {A I K L E : Type} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (c : I → L) (gen : adjoin K (Set.range c) = ⊤)
    (t : A → E) (ht : adjoin L (Set.range t) = ⊤)
    (U : IntermediateField (adjoin K (Set.range t)) E)
    (hc : ∀ i, algebraMap L E (c i) ∈ U) : U = ⊤ := by
  let T := adjoin K (Set.range t)
  have sub (x : E) (hx : x ∈ T) : x ∈ U := U.algebraMap_mem ⟨x,hx⟩
  have base (x : L) : algebraMap L E x ∈ U := by
    have hx : x ∈ adjoin K (Set.range c) := by rw [gen]; exact mem_top
    induction hx using adjoin_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      exact hc i
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply]
      exact sub _ (T.algebraMap_mem x)
    | add _ _ _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | inv _ _ ha => rw [map_inv₀]; exact U.inv_mem ha
    | mul _ _ _ _ ha hb => rw [map_mul]; exact U.mul_mem ha hb
  apply top_unique
  intro x htop
  clear htop
  have hx : x ∈ adjoin L (Set.range t) := by rw [ht]; exact mem_top
  induction hx using adjoin_induction with
  | mem _ h => exact sub _ (subset_adjoin K _ h)
  | algebraMap x => exact base x
  | add _ _ _ _ ha hb => exact U.add_mem ha hb
  | inv _ _ ha => exact U.inv_mem ha
  | mul _ _ _ _ ha hb => exact U.mul_mem ha hb

theorem genericSlice {A J D K L E : Type} [Field K] [Field L] [Field E]
    [Fintype J] [Fintype D] [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (c : J × D → L) (hc : AlgebraicIndependent K c) (gen : adjoin K (Set.range c) = ⊤)
    (t : A → E) (ht : adjoin L (Set.range t) = ⊤)
    (a : J → D → E) (ha : ∀ j d, a j d ∈ adjoin K (Set.range t))
    (heq : ∀ j, ∑ d, algebraMap L E (c (j,d)) * a j d = 0)
    (G : Finset J) (hG : ∀ j ∈ G, ∃ d, a j d ≠ 0)
    (hdim : Algebra.trdeg K (adjoin K (Set.range t)) ≤ (G.card : Cardinal)) :
    Algebra.IsAlgebraic L E := by
  classical
  choose d hd using (fun j : ↥G => hG j.val j.property)
  let p : ↥G → J × D := fun j => (j.val, d j)
  have hp : Function.Injective p := by
    intro i j e
    exact Subtype.ext (congrArg Prod.fst e)
  let T := adjoin K (Set.range t)
  let I := {z : J × D // z ∉ Set.range p}
  let y : I → E := fun z => algebraMap L E (c z.val)
  let U := adjoin T (Set.range y)
  have hfree (z : J × D) (hz : z ∉ Set.range p) : algebraMap L E (c z) ∈ U :=
    subset_adjoin T (Set.range y) (Set.mem_range_self (f := y) ⟨z,hz⟩)
  have hu : U = ⊤ := by
    refine generated_tower c gen t ht U fun z => ?_
    by_cases hz : z ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hz
      refine recover_row U (a j.val) (fun i => algebraMap L E (c (j.val,i))) (d j)
        (hd j) (fun i => U.algebraMap_mem ⟨_,ha j.val i⟩) ?_ (heq j.val)
      intro i hi
      apply hfree
      rintro ⟨k,hk⟩
      have eq : k = j := Subtype.ext (congrArg Prod.fst hk)
      subst k
      exact hi (congrArg Prod.snd hk).symm
    exact hfree z hz
  have hcard : G.card + Fintype.card I = Fintype.card (J × D) := by
    have he := Fintype.card_congr (Equiv.ofInjective p hp)
    have hle := Fintype.card_le_of_injective _ hp
    unfold I
    rw [Fintype.card_subtype_compl (fun z => z ∈ Set.range p), ← he]
    rw [Fintype.card_coe] at hle ⊢
    omega
  have hub : Algebra.trdeg K E ≤ Fintype.card (J × D) := by
    rw [← trdeg_add_eq K T, ← hcard, Nat.cast_add]
    exact add_le_add hdim (generated_trdeg_le y hu)
  have hlb := hc.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype] at hlb
  rw [← trdeg_eq_zero_iff]
  by_contra hn
  have hbot := add_le_add hlb (Cardinal.one_le_iff_ne_zero.mpr hn)
  rw [trdeg_add_eq K L, ← Nat.cast_succ] at hbot
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp (hbot.trans hub))

end AlgebraicLifting.Core
