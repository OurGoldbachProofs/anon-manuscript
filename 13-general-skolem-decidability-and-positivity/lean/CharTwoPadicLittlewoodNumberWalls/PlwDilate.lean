module

public import CharTwoPadicLittlewoodNumberWalls.PlwFolding
public import CharTwoPadicLittlewoodNumberWalls.PlwTransferNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*}

variable {U : ℕ → ℕ → K} {period : ℕ}

/-- The even subsequences have a common period, and the odd
positions contain the next layer. Indices start at zero. -/
def Layers (period : ℕ) (U : ℕ → ℕ → K) : Prop :=
  (∀ k n, U k (2*n+1) = U (k+1) n) ∧
  (∀ k n, U k (2*n+2*period) = U k (2*n))

theorem layer_period (hu : Layers period U) (k n p : ℕ) :
    U k (2*n+(2*period)*p) = U k (2*n) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2*n+(2*period)*(p+1) = 2*(n+period*p)+2*period by ring, hu.2,
      show 2*(n+period*p) = 2*n+(2*period)*p by ring, ih]

variable [Field K]

def layerResponse (period : ℕ) {d : ℕ} (S : ℕ → K) (a : Fin (d+1) → K) (p i : ℕ) : K :=
  ∑ j, (S (i+p*(j.val+period)) - S (i+p*j.val)) * a j

/-- A degree d+period multiplier with the factor X^period−1 need only cancel d+period
coefficients. Each lift acquires one additional vanishing coefficient. -/
def HasSeed (period : ℕ) (S : ℕ → K) : Prop :=
  ∃ d s : ℕ, ∃ a : Fin (d+1) → K, a (Fin.last d) ≠ 0 ∧
    ∀ i < d+period, layerResponse period S a 1 (s+i) = 0

theorem lift_layerResponse (hu : Layers period U) {k d p s l : ℕ} {a : Fin (d+1) → K}
    (hz : ∀ i < l, layerResponse period (U (k+1)) a p (s+i) = 0) :
    ∀ i < 2*l+1, layerResponse period (U k) a (2*p) (2*s+i) = 0 := by
  intro i hi
  rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
  · apply Finset.sum_eq_zero
    intro b _
    rw [show 2*s+i+2*p*(b.val+period) = 2*(s+j+p*b.val)+(2*period)*p by rw [hj]; ring,
      show 2*s+i+2*p*b.val = 2*(s+j+p*b.val) by rw [hj]; ring,
      layer_period hu, sub_self, zero_mul]
  · rw [← hz j (by omega)]
    unfold layerResponse
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show 2*s+i+2*p*(b.val+period) = 2*(s+j+p*(b.val+period))+1 by rw [hj]; ring,
      show 2*s+i+2*p*b.val = 2*(s+j+p*b.val)+1 by rw [hj]; ring,
      hu.1, hu.1]

theorem layerResponse_scale (hu : Layers period U) (r k : ℕ) (hs : HasSeed period (U (k+r))) :
    ∃ d s : ℕ, ∃ a : Fin (d+1) → K, a (Fin.last d) ≠ 0 ∧
      ∀ i < 2^r*(d+period)+2^r-1, layerResponse period (U k) a (2^r) (s+i) = 0 := by
  induction r generalizing k with
  | zero => simpa [HasSeed] using hs
  | succ r ih =>
    obtain ⟨d,s,a,ha,hz⟩ := ih (k+1) (by rwa [show k+1+r=k+r.succ by omega])
    refine ⟨d,2*s,a,ha,fun i hi => ?_⟩
    rw [pow_succ', mul_assoc] at hi
    rw [pow_succ']
    exact lift_layerResponse hu hz i (by omega)

theorem layerResponse_denominator (hper : 0 < period) {d p : ℕ} (hp : 0 < p) {a : Fin (d+1) → K}
    (ha : a (Fin.last d) ≠ 0) :
    ∃ q : Fin (p*(d+period)+1) → K, q ≠ 0 ∧
      ∀ (S : ℕ → K) (i : ℕ), coeff S q i = layerResponse period S a p i := by
  let n := p*(d+period)
  let f (j : Fin (d+1)) : Fin (n+1) := ⟨p*(j.val+period),
    Nat.lt_succ_of_le (Nat.mul_le_mul_left p (by omega))⟩
  let g (j : Fin (d+1)) : Fin (n+1) := ⟨p*j.val,
    Nat.lt_succ_of_le (Nat.mul_le_mul_left p (by omega))⟩
  let q (k : Fin (n+1)) :=
    ∑ j, ((if f j = k then a j else 0) - (if g j = k then a j else 0))
  have hf (j : Fin (d+1)) : f j = Fin.last n ↔ j = Fin.last d := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_last, Fin.val_last]
    exact ⟨fun h => Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hp h),
      fun h => by simp [f,n,h]⟩
  have hg (j : Fin (d+1)) : g j ≠ Fin.last n :=
    fun e => Nat.ne_of_lt (show j.val < d+period by omega)
      (Nat.eq_of_mul_eq_mul_left hp (congrArg Fin.val e))
  refine ⟨q, ?_, ?_⟩
  · intro h
    have hv := congrFun h (Fin.last n)
    simp [q, hf, hg, ha] at hv
  · intro S i
    simp only [coeff, q, Finset.mul_sum, mul_sub, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, layerResponse, sub_mul, f, g]

theorem layers_littlewood (hper : 0 < period) (hu : Layers period U) (hs : ∀ n : ℕ, ∃ k ≥ n, HasSeed period (U k)) (B : ℕ) :
    ¬ Bounded (U 0) B := by
  obtain ⟨k,hk,hseed⟩ := hs B
  obtain ⟨d,s,a,ha,hz⟩ := layerResponse_scale hu k 0 (by simpa using hseed)
  obtain ⟨q,hq,he⟩ := layerResponse_denominator hper (Nat.two_pow_pos k) ha
  intro h
  obtain ⟨i,hi,hn⟩ := h s _ q hq
  have hp : k < 2^k := Nat.lt_two_pow_self
  exact hn ((he (U 0) (s+i)).trans (hz i (by omega)))

end Plw
