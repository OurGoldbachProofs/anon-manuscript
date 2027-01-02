import LogFreeHybridLargeSieve.CoreLemmasConductor
import LogFreeHybridLargeSieve.CoreLemmasHybrid
import LogFreeHybridLargeSieve.CoreLemmasAnalysis
import LogFreeHybridLargeSieve.CoreLemmasLines
import LogFreeHybridLargeSieve.CoreLemmasPairs
import LogFreeHybridLargeSieve.CoreLemmasMoment
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

variable {ι : Type} [Fintype ι]

def form (M : ι → ι → ℂ) (c : ι → ℂ) :=
  (∑ i, ∑ j, star (c i) * M i j * c j).re

theorem diagonal [DecidableEq ι] (D : ι → ι → ℂ) (c : ι → ℂ) (B₀ : ℝ)
    (hoff : ∀ i j, i ≠ j → D i j = 0) (hd : ∀ i, (D i i).re ≤ B₀) :
    form D c ≤ B₀ * energy c := by
  unfold form energy
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [mul_right_comm, mul_comm (star _), Complex.star_def, Complex.mul_conj,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.normSq_eq_norm_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  · intro j _ h
    rw [hoff i j (Ne.symm h), mul_zero, zero_mul]
  · simp

/-- Local comparison after Fourier inversion. The perturbation is measured
against the extremal energy of the unmodified matrix. -/
theorem projectiveBlock [DecidableEq ι] (F D : ι → ι → ℂ) (u : ι → ℂ)
    (R A b C δ M : ℝ) (hu : energy u = 1) (he : form F u = M)
    (hd : ∀ i, (D i i).re ≤ C*(R + A^2/(R*b)))
    (hoff : ∀ i j, i ≠ j → D i j = 0)
    (hδ : δ ≤ 1/2) (hm : 0 ≤ M)
    (hder : |form F u - form D u| ≤ δ*M) :
    M ≤ 2*C*(R + A^2/(R*b)) := by
  have h := diagonal D u _ hoff hd
  rw [hu] at h
  linarith [(abs_le.mp hder).2, mul_le_mul_of_nonneg_right hδ hm]

theorem theoremOne [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]
    (F D : ι → ι → ℂ) (u : ι → ℂ) (R A b C δ M r : ℝ)
    (hu : energy u = 1) (he : form F u = M)
    (hd : ∀ i, (D i i).re ≤ C*(R + A^2/(R*b)))
    (hoff : ∀ i j, i ≠ j → D i j = 0)
    (hδ : δ ≤ 1/2) (hm : 0 ≤ M)
    (hder : |form F u - form D u| ≤ δ*M)
    (f : α → ι → ℂ) (hr : 0 < r)
    (rows : ∀ a b, corr (f a) (f b) = if a = b then (r : ℂ) else 0)
    (x p : ℝ → ι → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hz : ∀ t a, corr (f a) (fun i => x t i - p t i) = 0)
    (hi : MeasureTheory.Integrable (fun t => energy (p t)))
    (hj : MeasureTheory.Integrable (fun t => (∑ a, ‖corr (f a) (x t)‖^2)/r))
    (hpos : (∫ t, energy (p t)) ≤ M*E) :
    max (∫ t, (∑ a, ‖corr (f a) (x t)‖^2)/r) (∫ t, energy (p t)) ≤
      2*C*(R+A^2/(R*b))*E := by
  have h := projectiveBlock F D u R A b C δ M hu he hd hoff hδ hm hder
  have hc := MeasureTheory.integral_mono hj hi (fun t => chart f (x t) (p t) r hr rows (hz t))
  exact (max_le hc le_rfl).trans (hpos.trans (mul_le_mul_of_nonneg_right h hE))

/-- Narrow-window reduction at the two dyadic scales with the geometric
constants absorbed into the window width and the Plancherel constant. -/
theorem theoremTwo (y w : ι → ℝ) (Q T N K A C Δ : ℝ) (k : ℕ)
    (ht : 0 < T) (hq : 0 < Q) (ha : 0 < A) (hk : 0 < K) (hn : 0 < N)
    (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f)
    (g : ℝ → ℝ → ℝ)
    (plancherel : Δ ≤ 8*Real.pi*k.totient*(T^2*(∫ z, f z)))
    (localize : ∀ z, let D := N/(8*A^2*K*T)
                     let b := 1/(8*D)
                     MeasureTheory.IntegrableOn (g z) (Set.Icc (-b) b) ∧
                     (∀ t ∈ Set.Icc (-b) b, (f z / Q)/4 ≤ g z t) ∧
                     (∫ t in Set.Icc (-b) b, g z t) ≤ b*C*(Q+A^2/(Q*b))*window T y w z) :
    Δ ≤ 16*Real.pi*C*k.totient*(Q^2*T+N/K)*(∑ i, w i) := by
  have e (z : ℝ) : f z ≤ (2*C)*(Q^2+N/(K*T))*window T y w z := by
    obtain ⟨hi,hl,hu⟩ := localize z
    have h := narrow A Q (N/(8*A^2*K*T)) C (window T y w z) (f z/Q)
      (by positivity) hq (g z) hi hl hu
    apply ((div_le_iff₀ hq).mp h).trans
    exact le_of_eq (by field_simp)
  have h := centerBound y w f T Q N K (2*C) ht hf e
  exact plancherel.trans ((mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 8*Real.pi*(k.totient : ℝ))).trans (le_of_eq (by ring)))

theorem theoremThree (C : ℝ) :
    ∃ q j K : ℕ, let n := 2^j
                 let N := U q (2*n-1)
                 q.Prime ∧ 5 ≤ q ∧ U q (2*n) = q*K ∧ Nat.Coprime q K ∧
                 N < K ∧ q^2*K ≤ (q^2+1)*N ∧
                 C < 9*((q:ℝ)-2)/(256*q.size) ∧
                 9*((q:ℝ)-2)/(256*q.size) < testRatio q n ((N:ℝ)/K) (logs q n) := by
  obtain ⟨q,hp,hq,h⟩ := unbounded C
  obtain ⟨j,K,he,hc,hl,hu,hr⟩ := witness q hp hq
  exact ⟨q,j,K,hp,hq,he,hc,hl,hu,h,hr⟩

theorem theoremFour (k : ℕ) (hk : 2 ≤ k) (A T R J L C X Y Z : ℝ)
    (ha : 0 < A) (ht : 0 < T) (hr : 0 < R) (hj : 0 < J)
    (hl : 1 ≤ L) (hc : 0 ≤ C)
    (hs : T ≤ A / L ^ (((B k + 1 : ℕ) : ℝ) / ((k-1 : ℕ) : ℝ)))
    (hX : X ≤ C*((A*T)^k + A*T^(2*k-1)*L^(B k+1)))
    (hY : Y ≤ C*((A*T)^k + A*T^(2*k-1)*L^(Bp k)))
    (hz : (A*T)^(2*k)*Z ≤ R*X + A^(2*k)/(R*(A*J/T))*Y) :
    Z ≤ 2*C*(R/(A*T)^k+(A/T)^(k-1)/(R*J)) := by
  have e := threshold k hk A T L ht hl hs
  have hx : X ≤ C*((A*T)^k+(A*T)^k) := hX.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (e _ le_rfl) _) hc)
  have hy : Y ≤ C*((A*T)^k+(A*T)^k) := hY.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (e _ (exponent k hk).2) _) hc)
  rw [← normalize k hk A T R J ha ht hr hj]
  apply (le_div_iff₀' (show 0 < (A*T)^(2*k) by positivity)).mpr at hz
  have h := add_le_add (mul_le_mul_of_nonneg_left hx hr.le)
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ A^(2*k)/(R*(A*J/T))))
  apply hz.trans
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (A*T)^(2*k))).trans
  rw [two_mul k, pow_add (A*T)]
  field_simp
  exact le_of_eq (by ring)
theorem centeredCertificate (s : Finset ℕ) (l scale y z : ℝ)
    (m n a b : ℕ) (h : ∀ q ∈ s, 0 < q ∧ Nat.Coprime (m*b*(a*n)) q) :
    l * Real.sinc ((y-z)*l/2) / scale * (∑ q ∈ s, primitive (m*b) (a*n) q) =
      gram s l scale (-y) (-z) ((n:ℤ)*a-b*m) := by
  simpa only [Nat.cast_mul, mul_comm (a:ℤ) (n:ℤ), mul_comm (m:ℤ) (b:ℤ)] using
    primitiveGram conductorLaw s l scale y z (m*b) (a*n) h

theorem primeBlowup (q : ℕ) [NeZero q] (hp : q.Prime) (hq : 5 ≤ q) :
    ∃ j K : ℕ, ∃ hK : NeZero K,
      let N := U q (2*2^j-1)
      Nat.Coprime q K ∧ N < K ∧ q^2*K ≤ (q^2+1)*N ∧
      9*((q:ℝ)-2)/(256*q.size) < @rayleigh q K j _ hK := by
  obtain ⟨j,K,he,hc,hl,hu,hr⟩ := witness q hp hq
  let : NeZero K := ⟨by omega⟩
  exact ⟨j,K,inferInstance,hc,hl,hu,by rw [rayleighEq conductorLaw hp hq j he]; exact hr⟩

theorem unboundedSlices (C : ℝ) :
    ∃ q K j : ℕ, ∃ hq : NeZero q, ∃ hK : NeZero K,
      q.Prime ∧ 5 ≤ q ∧ Nat.Coprime q K ∧ C < @rayleigh q K j hq hK := by
  obtain ⟨q,hp,hq,h⟩ := unbounded C
  let : NeZero q := ⟨hp.ne_zero⟩
  obtain ⟨j,K,hK,hc,_,_,he⟩ := primeBlowup q hp hq
  exact ⟨q,K,j,inferInstance,hK,hp,hq,hc,h.trans he⟩

theorem modulusRange (K N q : ℕ) (hk : 0 < K) (hq : 0 < q)
    (h : N < K) (e : q^2*K ≤ (q^2+1)*N) :
    (1 + 1/(q:ℝ)^2)⁻¹ ≤ (N:ℝ)/K ∧ (N:ℝ)/K < 1 := by
  constructor
  · have he : (q:ℝ)^2*K ≤ ((q:ℝ)^2+1)*N := by exact_mod_cast e
    field_simp
    linarith
  · exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h)

theorem shortRangeSums (k : ℕ) (hk : 2 ≤ k) (A T R J C X Y Z : ℝ)
    (ha : 1 ≤ A) (ht : 0 < T) (hr : 0 < R) (hj : 0 < J) (hc : 0 ≤ C)
    (hs : T ≤ A / Real.log (3*A) ^ (((B k + 1 : ℕ) : ℝ) / ((k-1 : ℕ) : ℝ)))
    (hX : X ≤ C*((A*T)^k + A*T^(2*k-1)*Real.log (3*A)^(B k+1)))
    (hY : Y ≤ C*((A*T)^k + A*T^(2*k-1)*Real.log (3*A)^(Bp k)))
    (hz : (A*T)^(2*k)*Z ≤ R*X + A^(2*k)/(R*(A*J/T))*Y) :
    Z ≤ 2*C*(R/(A*T)^k+(A/T)^(k-1)/(R*J)) := by
  have hl : 1 ≤ Real.log (3*A) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact theoremFour k hk A T R J _ C X Y Z (by linarith) ht hr hj hl hc hs hX hY hz

theorem mertensLower (H : Inputs) (v γ : ℝ) (hv : 2 ≤ v) (hg : γ ≤ 2/3)
    (hD : ∀ s : ℝ, 1 ≤ s →
      |s * ((∑ j ∈ Finset.Icc 1 ⌊s⌋₊, 1 / (j : ℝ)) - Real.log s) - γ * ⌊s⌋₊| ≤ 1/2) :
    1/6 ≤ ∑ n ∈ Finset.Icc 1 ⌊v⌋₊,
      (ArithmeticFunction.moebius n : ℝ) / n * Real.log (v / n) := by
  let D := fun s : ℝ => s * ((∑ j ∈ Finset.Icc 1 ⌊s⌋₊, 1 / (j : ℝ)) - Real.log s) - γ * ⌊s⌋₊
  have he := H.balance v γ (by linarith)
  dsimp only at he
  rw [he]
  have hf := Nat.floor_le (show 0 ≤ v by linarith)
  have hb : (∑ n ∈ Finset.Icc 1 ⌊v⌋₊,
      (ArithmeticFunction.moebius n : ℝ)*D (v/n)) ≤ v/2 := by
    apply le_trans (b := ∑ _n ∈ Finset.Icc 1 ⌊v⌋₊, (1:ℝ)/2)
    · refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
      have hpos : 0 < (n:ℝ) := by exact_mod_cast h1
      have hle : (n:ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast h2
      have h := hD (v/n) ((one_le_div hpos).mpr (hle.trans hf))
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_mul hμ h (abs_nonneg _) zero_le_one).trans (by norm_num)
    simp [Nat.card_Icc]
    linarith
  unfold D at hb
  have hp : 0 < v := by linarith
  have h1 := (div_le_iff₀ hp).mpr (show γ ≤ 1/3*v by linarith)
  have h2 := (div_le_iff₀ hp).mpr (hb.trans (le_of_eq (show v/2 = 1/2*v by ring)))
  linarith

theorem manuscriptWindow (y w : ι → ℝ) (Q T N K A C Δ : ℝ) (k : ℕ)
    (ht : 0 < T) (hq : 0 < Q) (ha : 0 < A) (hk : 0 < K) (hn : 0 < N)
    (hc : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f)
    (g : ℝ → ℝ → ℝ)
    (plancherel : Δ ≤ 8*Real.pi*k.totient*(T^2*(∫ z, f z)))
    (localize : ∀ z, let D := 2*N/(A^2*K*T)
                     let b := 1/(8*D)
                     MeasureTheory.IntegrableOn (g z) (Set.Icc (-b) b) ∧
                     (∀ t ∈ Set.Icc (-b) b, (f z / Q)/4 ≤ g z t) ∧
                     (∫ t in Set.Icc (-b) b, g z t) ≤ b*C*(Q+A^2/(Q*b))*window T y w z) :
    Δ ≤ 256*Real.pi*C*k.totient*(Q^2*T+N/K)*(∑ i, w i) := by
  have e := theoremTwo y w Q T (16*N) K A C Δ k ht hq ha hk (by positivity) f hf g plancherel
  rw [show 16*N/(8*A^2*K*T) = 2*N/(A^2*K*T) by field_simp; norm_num] at e
  apply (e localize).trans
  have h : Q^2*T+16*N/K ≤ 16*(Q^2*T+N/K) := by
    rw [mul_div_assoc]
    linarith [show 0 ≤ Q^2*T by positivity]
  have h1 := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 16*Real.pi*C*k.totient by positivity)
  exact (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun i _ => hw i))).trans
    (le_of_eq (by ring))

theorem reducedShift (m n c K : ℤ) (h : IsCoprime m n) (hd : K ∣ m-c*n) :
    IsCoprime ((m-c*n)/K) n := by
  have he : IsCoprime (c*n+K*((m-c*n)/K)) n := by
    rw [Int.mul_ediv_cancel' hd, add_sub_cancel]
    exact h
  exact he.of_mul_add_right_left.of_mul_left_right

theorem shiftedSpacing (H : Inputs) (r A : ℕ) (m : Fin r → ℤ) (a : Fin r → ℕ)
    (K c : ℤ) (u v : ℝ) (hA : 0 < A) (hu : u ≤ v)
    (hd : ∀ i, K ∣ m i - c*a i)
    (ha : ∀ i, A ≤ a i ∧ a i < 2*A)
    (hb : ∀ i, u ≤ ((↑((m i - c*a i)/K) : ℝ) / a i) ∧
      ((↑((m i - c*a i)/K) : ℝ) / a i) ≤ v)
    (hi : ∀ i j, m i * a j = m j * a i → i = j) :
    (r : ℝ) ≤ 1 + 4*(A:ℝ)^2*(v-u) := by
  apply H.spacing r A (fun i => (m i-c*a i)/K) a u v hA hu ha hb
  intro i j e
  have p (i : Fin r) : (a i : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le hA (ha i).1).ne'
  have he := (div_eq_div_iff (p i) (p j)).mp e
  have hz : ((m i-c*a i)/K)*(a j:ℤ) = ((m j-c*a j)/K)*(a i:ℤ) := by exact_mod_cast he
  apply hi
  apply sub_eq_zero.mp
  rw [shift _ _ _ _ _ _ (hd i) (hd j), hz, sub_self, mul_zero]

end LogFreeHybridLargeSieve
