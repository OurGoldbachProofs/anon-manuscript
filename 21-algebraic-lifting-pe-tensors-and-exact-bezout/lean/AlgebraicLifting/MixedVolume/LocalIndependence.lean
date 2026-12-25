import AlgebraicLifting.MixedVolume.LocalPoint
import AlgebraicLifting.Core.WeightedGrowth

/-!
# Independence over the parameter subalgebra

The coefficient at the first exponent in lexicographic order lies in the
parameter ideal. The same exponent works simultaneously in all local rings.
-/
noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial AlgebraicLifting.Core.Simplex RingTheory.Sequence Finset
open scoped Pointwise

variable {A ι K : Type}

/-- Pick the initial exponent before choosing the ring or the coefficients. -/
theorem initial_coefficient (l : List ι) (e : A → ι → ℕ)
    (s : Finset A) (hs : s.Nonempty)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, (∀ i ∈ l, e a i = e b i) → a = b) :
    ∃ a ∈ s, ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
      (g : ι → R) (v : A → M), IsWeaklyRegular M (l.map g) →
      (∑ b ∈ s, (l.map (fun i => g i ^ e b i)).prod • v b) = 0 →
      v a ∈ Ideal.ofList (l.map g) • (⊤ : Submodule R M) := by
  classical
  induction l generalizing s with
  | nil =>
    obtain ⟨a,ha⟩ := hs
    refine ⟨a,ha,?_⟩
    intro R M _ _ _ g v _ he
    rw [sum_eq_single_of_mem a ha (fun b hb hne =>
      (hne (hinj b hb a ha (by simp))).elim)] at he
    simp only [List.map_nil,List.prod_nil,one_smul] at he
    rw [he]; exact zero_mem _
  | cons i l ih =>
    obtain ⟨a,ha,hmin⟩ := exists_min_image s (fun b => e b i) hs
    let t := s.filter (fun b => e b i = e a i)
    have ht : t.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    have ht' (b) (hb : b ∈ t) (c) (hc : c ∈ t)
        (hh : ∀ j ∈ l, e b j = e c j) : b = c := by
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨hc,hc'⟩ := mem_filter.mp hc
      apply hinj b hb c hc
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hb'.trans hc'.symm
      · exact hh j hj
    obtain ⟨b,hb,hb'⟩ := ih t ht ht'
    refine ⟨b,(mem_filter.mp hb).1,?_⟩
    intro R M _ _ _ g v hreg he
    rw [List.map_cons,isWeaklyRegular_cons_iff] at hreg
    let w (c : A) := (l.map (fun j => g j ^ e c j)).prod
    have hz : (∑ c ∈ s, g i ^ (e c i - e a i) • (w c • v c)) = 0 := by
      apply hreg.1.pow (e a i)
      change g i ^ e a i • _ = g i ^ e a i • (0 : M)
      rw [smul_sum,smul_zero]
      refine (sum_congr rfl ?_).trans he
      intro c hc
      rw [← mul_smul,← pow_add,Nat.add_sub_of_le (hmin c hc),← mul_smul]
      rfl
    let P := g i • (⊤ : Submodule R M)
    let π := P.mkQ
    have hh : (∑ c ∈ t, w c • π (v c)) = 0 := by
      have heq := congrArg π hz
      rw [map_sum,map_zero] at heq
      refine (sum_congr rfl ?_).trans ((sum_subset (filter_subset _ _) ?_).trans heq)
      · intro c hc
        rw [(mem_filter.mp hc).2, Nat.sub_self,pow_zero,one_smul,map_smul]
      · intro c hc hct
        have hne : e c i ≠ e a i := fun h => hct (mem_filter.mpr ⟨hc,h⟩)
        have hpos : 0 < e c i - e a i := Nat.sub_pos_of_lt (lt_of_le_of_ne
          (hmin c hc) (Ne.symm hne))
        obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hd,pow_succ',mul_smul]
        exact (Submodule.Quotient.mk_eq_zero P).mpr
          ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_,Submodule.mem_top,rfl⟩)
    have hmem := hb' R (QuotSMulTop (g i) M) g (π ∘ v) hreg.2 hh
    have hq : v b ∈ Submodule.comap π (Ideal.ofList (l.map g) • ⊤) := hmem
    rw [Submodule.comap_smul_top_of_surjective _ π (Submodule.mkQ_surjective P),
      Submodule.ker_mkQ, sup_comm] at hq
    rw [List.map_cons,Ideal.ofList_cons_smul]
    exact hq

variable [Field K] [Fintype ι]

theorem parameter_independent (f : ι → MvPolynomial ι K)
    {S B : Type} [Fintype B] [Fintype A] (x : S → ι → K)
    (h : ∀ s, IsIsolatedZero f (x s)) (p : B → MvPolynomial ι K)
    (hp : ∀ c : B → K, (∀ s,
      algebraMap _ (pointRing (x s)) (∑ b, c b • p b) ∈ equationIdeal f (x s)) →
      ∀ b, c b = 0)
    (e : A → ι → ℕ) (he : Function.Injective e) :
    LinearIndependent K (fun z : B × A => p z.1 * mon f (e z.2)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let t := univ.filter (fun a => ∃ b, c (b,a) ≠ 0)
  let q (a : A) := ∑ b, c (b,a) • p b
  have hv : ∑ a ∈ t, mon f (e a) * q a = 0 := by
    rw [Fintype.sum_prod_type,sum_comm] at hc
    unfold t
    rw [sum_filter_of_ne]
    · simp only [q,mul_sum,mul_smul_comm]
      simp only [mul_comm (mon f _)]
      exact hc
    · intro a _ hne
      by_contra! hbad
      simp [q,hbad] at hne
  by_contra! hbad
  obtain ⟨⟨b,a⟩,hba⟩ := hbad
  have ht : t.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,b,hba⟩⟩
  let l := (univ : Finset ι).toList
  obtain ⟨a,ha,hlead⟩ := initial_coefficient l e t ht
    (fun _ _ _ _ h => he (funext fun i => h i (by simp [l])))
  obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
  apply hb
  apply hp (fun b => c (b,a)) _ b
  intro s
  let φ := algebraMap (MvPolynomial ι K) (pointRing (x s))
  have hm := hlead _ _ (φ ∘ f) (φ ∘ q) (h s).regular.toIsWeaklyRegular
  rw [equationIdeal_eq]
  have heq : (∑ j ∈ t, (l.map fun i => (φ ∘ f) i ^ e j i).prod • (φ ∘ q) j) = 0 := by
    refine Eq.trans ?_ ((congrArg φ hv).trans (map_zero _))
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [← List.prod_toFinset _ (Finset.nodup_toList _),smul_eq_mul]
    simp [mon]
  have hmem := hm heq
  rw [Ideal.smul_eq_mul,Ideal.mul_top] at hmem
  exact hmem

end AlgebraicLifting.MixedVolume
