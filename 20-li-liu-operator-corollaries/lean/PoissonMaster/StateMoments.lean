import PoissonMaster.EventLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace PoissonMaster.EventMoments
noncomputable section

def covered (ns keys : List ℕ) :=
  ns.all fun n => keys.any fun i => keys.any fun j => i+j == n

theorem decompose {ns keys : List ℕ} (h : covered ns keys = true) (n : ℕ) (hn : n ∈ ns) :
    ∃ i ∈ keys, ∃ j ∈ keys, i+j = n := by
  simpa only [List.any_eq_true,beq_iff_eq] using List.all_eq_true.mp h n hn

/-- Variances of the raw monomial rows. The variance of the last
coordinate is set to its upper bound one. -/
def evenMoment (v : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => (2*(j:ℚ)+1)*v*evenMoment v j

def envelope (vs : List ℚ) (n : ℕ) : ℚ :=
  (vs.zipIdx.map fun (v,j) => evenMoment v (n/10^j%10)).prod

def costs (keys : List ℕ) (vs : List ℚ) (S : ℤ) (C : ℚ) :=
  keys.all fun i => decide (envelope vs i / S ≤ C)

/-- PSD of the state functional, in Wick coordinates and on the
two raw coordinate vectors eᵢ ± eⱼ. Both act on the same monomial moments. -/
structure State (T : Table) (keys : List ℕ) (m : Moments) : Prop where
  gram : ∀ A, (∀ r ∈ A, r.length = T.width) → 0 ≤ ev T.labels (T.coeff A) m
  pair : ∀ i ∈ keys, ∀ j ∈ keys, 2*|m (i+j)| ≤ m (i+i) + m (j+j)

namespace Table
variable (T : Table)

structure Joint (keys : List ℕ) (vs : List ℚ) (L : Law) : Prop where
  mean : ∀ A, (∀ r ∈ A, r.length = T.width) → ev T.labels (T.coeff A) L.M = T.avg A
  diagonal : ∀ i ∈ keys, L.M (i+i) ≤ ((envelope vs i / T.scale : ℚ) : ℝ)
  plus : State T keys L.P

def jointStates (k : ℚ) (keys : List ℕ) (vs : List ℚ) (L : Law) (q : ℝ) : Prop :=
  T.Joint keys vs L ∧
  if k = 2 then
    State T keys L.Q ∧ (∀ n ∈ T.labels, T.high n = false → L.W n = 0) ∧
    T.scale * (origin T.labels L.P + origin T.labels L.Q) = q ∧
    ∃ A B : Moments, State T keys A ∧ State T keys B ∧
      (∀ i, 2*(A i + L.P i) = L.M i + L.W i) ∧
      (∀ i, 2*(B i + L.Q i) = L.M i - L.W i)
  else
    T.scale * origin T.labels L.P = q ∧
    ∃ A : Moments, State T keys A ∧ ∀ i, A i + L.P i = L.M i

theorem state_sum (a b m w : Moments) (e : ∀ i, 2*(a i+b i) = m i+w i)
    (g : Gram) :
    2*(ev T.labels (T.coeff g) a+ev T.labels (T.coeff g) b) =
      ev T.labels (T.coeff g) (fun i => m i+w i) := by
  rw [← ev_add]
  have eq : (fun i => m i+w i) = fun i => (a i+b i)+(a i+b i) := by
    funext i
    linarith only [e i]
  rw [eq]
  simp only [ev_add,two_mul]

theorem of_states (k : ℚ) (keys : List ℕ) (vs : List ℚ) (L : Law) (q : ℝ)
    (cov : covered T.labels keys = true) (fee : costs keys vs T.scale T.C = true)
    (hs : T.jointStates k keys vs L q) : T.hypothesis k L q := by
  obtain ⟨base,state⟩ := hs
  have cap (i : ℕ) (hi : i ∈ keys) : L.M (i+i) ≤ T.C :=
    (base.diagonal i hi).trans (Rat.cast_le.mpr (of_decide_eq_true (List.all_eq_true.mp fee i hi)))
  unfold hypothesis
  by_cases hk : k = 2
  · simp only [hk,↓reduceIte] at state ⊢
    obtain ⟨minus,low,origin_eq,A,B,pa,pb,ea,eb⟩ := state
    have bound (n : ℕ) (hn : n ∈ T.labels) :
        |L.P n| ≤ T.C ∧ |L.Q n| ≤ T.C ∧ |L.W n| ≤ T.C := by
      obtain ⟨i,hi,j,hj,rfl⟩ := decompose cov n hn
      have total : |A (i+j)|+|L.P (i+j)|+|B (i+j)|+|L.Q (i+j)| ≤ T.C := by
        linarith only [cap i hi,cap j hj,pa.pair i hi j hj,pb.pair i hi j hj,
          base.plus.pair i hi j hj,minus.pair i hi j hj,
          ea (i+i),ea (j+j),eb (i+i),eb (j+j)]
      have sd : L.W (i+j) = A (i+j)+L.P (i+j)-(B (i+j)+L.Q (i+j)) := by
        linarith only [ea (i+j),eb (i+j)]
      have ha := abs_nonneg (A (i+j))
      have hb := abs_nonneg (B (i+j))
      refine ⟨by linarith only [total,ha,hb,abs_nonneg (L.Q (i+j))],
        by linarith only [total,ha,hb,abs_nonneg (L.P (i+j))],?_⟩
      rw [sd]
      exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
        (by linarith only [total]))
    refine ⟨⟨base.mean,low,fun n h => (bound n h).2.2,fun n h => (bound n h).1,
      fun n h => (bound n h).2.1,base.plus.gram,minus.gram,?_,?_⟩,origin_eq⟩
    · intro g hw
      rw [← T.state_sum A L.P L.M L.W ea g]
      linarith only [pa.gram g hw]
    · intro g hw
      simp only [sub_eq_add_neg]
      rw [← T.state_sum B L.Q L.M (fun i => -L.W i) (by simpa [sub_eq_add_neg] using eb) g]
      linarith only [pb.gram g hw]
  · simp only [hk,↓reduceIte] at state ⊢
    obtain ⟨origin_eq,A,pa,e⟩ := state
    refine ⟨⟨base.mean,?_,base.plus.gram,?_⟩,origin_eq⟩
    · intro n hn
      obtain ⟨i,hi,j,hj,rfl⟩ := decompose cov n hn
      linarith only [cap i hi,cap j hj,pa.pair i hi j hj,base.plus.pair i hi j hj,
        e (i+i),e (j+j),abs_nonneg (A (i+j))]
    · intro g hw
      rw [show L.M = fun i => A i + L.P i from funext fun i => (e i).symm,ev_add]
      linarith only [pa.gram g hw]

end Table
end
end PoissonMaster.EventMoments
