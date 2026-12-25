import AlgebraicLifting.OddTensor.ChartFree

/-! # Encoding independent affine samples over an extension field -/
noncomputable section
namespace AlgebraicLifting.OddTensor
open Matrix MvPolynomial Finset
variable {A B K L S : Type} [Field K] [Field L] [Algebra K L] {k r : ℕ}

def encoded (b : Fin k → L) (t : Fin k → A → K) (j : A) :=
  ∑ i, t i j • b i

theorem normalizedBasis (hk : 0 < k) (b : Module.Basis (Fin k) K L) :
    ∃ v : Fin k → L, (∑ i, v i) = 1 ∧ LinearIndependent K v := by
  let z := ∑ i, b i
  have hz : z ≠ 0 := by
    intro h
    have hv := Fintype.linearIndependent_iff.mp b.linearIndependent (fun _ => 1)
      (by simpa using h) ⟨0,hk⟩
    exact one_ne_zero hv
  refine ⟨fun i => b i / z, by rw [← Finset.sum_div]; exact div_self hz, ?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply Fintype.linearIndependent_iff.mp b.linearIndependent g
  simp only [Algebra.smul_def,mul_div_assoc',← Finset.sum_div] at hg
  simpa only [Algebra.smul_def] using (div_eq_zero_iff.mp hg).resolve_right hz

theorem encoded_injective {v : Fin k → L} (hv : LinearIndependent K v) :
    Function.Injective (encoded (K := K) (A := A) v) := by
  intro x y he
  funext i j
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp hv (fun a => x a j - y a j) ?_ i
  simp only [sub_smul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he j)

theorem affine_evaluation (v : Fin k → L) (hv : ∑ i, v i = 1) (t : Fin k → A → K)
    (f : MvPolynomial A K) (hf : f.totalDegree ≤ 1) :
    eval (encoded v t) (MvPolynomial.map (algebraMap K L) f) =
      ∑ i, v i * algebraMap K L (eval (t i) f) := by
  have mono (u : A →₀ ℕ) (hu : u ∈ f.support) (c : K) :
      eval (encoded v t) (MvPolynomial.map (algebraMap K L) (monomial u c)) =
        ∑ i, v i * algebraMap K L (eval (t i) (monomial u c)) := by
    have h : u.degree ≤ 1 := (le_totalDegree hu).trans hf
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0|h1
    · have he : u = 0 := Finsupp.ext fun i => Nat.eq_zero_of_le_zero
        ((Finsupp.le_degree i u).trans h0.le)
      rw [he,← C_apply]
      simp only [map_C,eval_C,← sum_mul,hv,one_mul]
    · have hmem : u ∈ Set.range (fun i : A => Finsupp.single i 1) := by
        rw [Finsupp.range_single_one]; exact h1
      obtain ⟨j,rfl⟩ := hmem
      rw [← C_mul_X_pow_eq_monomial, pow_one]
      simp only [map_mul,map_C,map_X,eval_C,eval_X,encoded,Algebra.smul_def,mul_sum]
      exact sum_congr rfl fun i _ => by ring
  rw [f.as_sum,map_sum,map_sum]
  simp only [map_sum,mul_sum]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun u hu => mono u hu _

variable [Fintype A] [Fintype B]

theorem rank_map_smul_le (M : Matrix A B K) (z : L) :
    (z • M.map (algebraMap K L)).rank ≤ M.rank := by
  apply (rank_by_minors _ _).mpr
  intro i j
  change (z • (algebraMap K L).mapMatrix (M.submatrix i j)).det = 0
  rw [det_smul, ← RingHom.map_det,(rank_by_minors _ _).mp le_rfl i j,map_zero,mul_zero]

theorem rank_additive_bound (M N : Matrix A B L) :
    (M+N).rank ≤ M.rank + N.rank := by
  simp only [rank_eq_finrank_span_cols]
  let U := Submodule.span L (Set.range M.col)
  let V := Submodule.span L (Set.range N.col)
  have h : Submodule.span L (Set.range (M+N).col) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_sup.mpr ⟨M.col j,Submodule.subset_span (Set.mem_range_self _),
      N.col j,Submodule.subset_span (Set.mem_range_self _),rfl⟩
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq U V))

theorem rank_sum_bound (M : Fin k → Matrix A B L) (h : ∀ i, (M i).rank ≤ r) :
    (∑ i, M i).rank ≤ k*r := by
  suffices ∀ s : Finset (Fin k), (∑ i ∈ s, M i).rank ≤ s.card*r by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,add_mul,one_mul,add_comm (_ * _)]
    exact (rank_additive_bound _ _).trans (Nat.add_le_add (h a) ih)

def baseChange (L : Type) [Field L] [Algebra K L] (M : Matrix A B (MvPolynomial A K)) :=
  M.map (MvPolynomial.map (algebraMap K L))

omit [Fintype A] [Fintype B] in
theorem baseChange_degree (M : Matrix A B (MvPolynomial A K))
    (hd : ∀ i j, (M i j).totalDegree ≤ 1) (i j) :
    (baseChange L M i j).totalDegree ≤ 1 := by
  apply Finset.sup_le
  exact fun d h => (le_totalDegree (support_map_subset _ (M i j) h)).trans (hd i j)

theorem encoded_rank (M : Matrix A B (MvPolynomial A K))
    (hd : ∀ i j, (M i j).totalDegree ≤ 1) (v : Fin k → L) (hv : ∑ i, v i = 1)
    (t : Fin k → A → K) (h : ∀ i, (atPoint M (t i)).rank ≤ r) :
    (atPoint (baseChange L M) (encoded v t)).rank ≤ k*r := by
  have he : atPoint (baseChange L M) (encoded v t) =
      ∑ i, v i • (atPoint M (t i)).map (algebraMap K L) := by
    ext j l
    rw [Matrix.sum_apply]
    exact affine_evaluation v hv t _ (hd j l)
  rw [he]
  exact rank_sum_bound _ (fun i => (rank_map_smul_le _ _).trans (h i))

def LowRank (M : Matrix A B (MvPolynomial A K)) (r : ℕ) :=
  {x : A → K // (atPoint M x).rank ≤ r}

theorem basisInjection (M : Matrix A B (MvPolynomial A K))
    (hd : ∀ i j, (M i j).totalDegree ≤ 1) (hk : 0 < k) (b : Module.Basis (Fin k) K L) :
    Nonempty ((Fin k → LowRank M r) ↪ LowRank (baseChange L M) (k*r)) := by
  obtain ⟨v,hv,hi⟩ := normalizedBasis hk b
  refine ⟨⟨fun t => ⟨encoded v (fun i => (t i).val),
    encoded_rank M hd v hv _ (fun i => (t i).property)⟩, ?_⟩⟩
  intro t u h
  have he : (fun i => (t i).val) = fun i => (u i).val :=
    encoded_injective hi (congrArg Subtype.val h)
  exact funext fun i => Subtype.ext (congrFun he i)

instance lowFinite [Finite K] (M : Matrix A B (MvPolynomial A K)) (r : ℕ) :
    Finite (LowRank M r) := by unfold LowRank; infer_instance

theorem powerCount [Finite K] [Finite L] (M : Matrix A B (MvPolynomial A K))
    (hd : ∀ i j, (M i j).totalDegree ≤ 1) (hk : 0 < k) (b : Module.Basis (Fin k) K L) :
    Nat.card (LowRank M r) ^ k ≤ Nat.card (LowRank (baseChange L M) (k*r)) := by
  obtain ⟨j⟩ := basisInjection (r := r) M hd hk b
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective j j.injective

end AlgebraicLifting.OddTensor
