import AffineShiftedStrip.InternalPrime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace AffineShiftedStrip.Deletion
open Finset OddChain Kloosterman Polynomial
noncomputable section

variable {R : Type} [CommRing R] [Fintype R]

/-- Unnormalized midpoint sum in the original two coordinates. -/
def midpoint (ψ : AddChar R ℂ) (c H r t a : R) :=
  ∑ y, ∑ x, ψ ((y^2-c^2)*x^2 - 2*H*x*y - a^2*y^2 + r*x + t*y)

theorem midpoint_eq (ψ : AddChar R ℂ) (c H r t a : R) :
    B ψ (coeff ψ c H r t) univ a = midpoint ψ c H r t a := by
  simp only [B,packet,coeff,gauss,midpoint,sum_mul]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Five-axis correlation with the normalizing factor on all five axes. -/
def localCorrelation (ψ : AddChar R ℂ) (A c H r t r' t' : R) :=
  ‖∑ a, ψ (A*a) * midpoint ψ c H r t a * starRingEnd ℂ (midpoint ψ c H r' t' a)‖ /
    (Fintype.card R:ℝ)^5

theorem normalized (ψ : AddChar R ℂ) (A c H r t r' t' : R) :
    localCorrelation ψ A c H r t r' t' = ‖raw ψ A c H r t r' t'‖ / (N (R:=R))^5 := by
  simp only [localCorrelation,raw,corr,midpoint_eq,N]

theorem zmod_quarter {v : ℕ} (hv : 1 ≤ v)
    (ψ : AddChar (ZMod (3^v)) ℂ) (hψ : ψ.IsPrimitive) (A c H r t r' t' : ZMod (3^v)) :
    localCorrelation ψ A c H r t r' t' / 3^((ternary v).v A) ≤
      16*(v+1:ℝ)^3*3^min (v/2) ((ternary v).v c) *
      Real.sqrt (Real.sqrt ((3:ℝ)^v)) / ((3:ℝ)^v)^2 := by
  rw [normalized]
  have h := (ternary v).uniform ψ hψ A c H r t r' t' hv
  simp only [N,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,loss,Q] at h
  change _ / ((3:ℕ):ℝ)^_ ≤ 16*(v+1:ℝ)^3*((3:ℕ):ℝ)^min (v/2) ((ternary v).v c) *
    Real.sqrt (Real.sqrt ((3:ℝ)^v)) / ((3:ℝ)^v)^2 at h
  simpa [N,ZMod.card] using h

theorem polynomial_quarter {p : (ZMod 3)[X]} (hm : p.Monic) (hp : Irreducible p)
    {v : ℕ} (hv : 1 ≤ v) (ψ : AddChar (AdjoinRoot (p^v)) ℂ) (hψ : ψ.IsPrimitive)
    (A c H r t r' t' : AdjoinRoot (p^v)) :
    letI := polyFinite hm
    let D := polynomial hm hp v
    localCorrelation ψ A c H r t r' t' / ((3:ℝ)^p.natDegree)^D.v A ≤
      16*(v+1:ℝ)^3*((3:ℝ)^p.natDegree)^min (v/2) (D.v c) *
      Real.sqrt (Real.sqrt ((3:ℝ)^(p.natDegree*v))) / ((3:ℝ)^(p.natDegree*v))^2 := by
  classical
  let := polyFinite hm
  let D := polynomial hm hp v
  have h := D.uniform ψ hψ A c H r t r' t' hv
  have q : D.Q = (3:ℝ)^p.natDegree := by
    change ((Fintype.card (ZMod 3)^p.natDegree : ℕ) : ℝ) = _
    rw [Nat.cast_pow,ZMod.card,Nat.cast_ofNat]
  rw [loss,← normalized,D.sizeR,q]
    at h
  simp only [← pow_mul] at h ⊢
  exact h

/-- Local reduced-conductor count, at fixed depth. -/
theorem depth_average [DecidableEq R] (C : OddChain R) (hv : 1 ≤ C.e)
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (c H r t r' t' : R) (k : ℕ) (hk : k ≤ C.e) :
    (∑ A ∈ C.layer k, localCorrelation ψ A c H r t r' t') / Fintype.card R ≤
      16*(C.e+1:ℝ)^3*C.loss c * Real.sqrt (Real.sqrt (N (R:=R))) / (N (R:=R))^2 := by
  let L := 16*(C.e+1:ℝ)^3*C.loss c * Real.sqrt (Real.sqrt (N (R:=R))) / (N (R:=R))^2
  have hq := C.posQ
  have hn := posN (R:=R)
  have hc : (#(C.layer k):ℝ) ≤ C.Q^(C.e-k) := by
    unfold Q
    rw [← Nat.cast_pow,← C.count k hk]
    exact Nat.cast_le.mpr (card_le_card fun _ ha => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp ha).2.ge⟩)
  have hl : 0 ≤ L := by unfold L loss; positivity
  apply (div_le_iff₀ hn).mpr
  refine (sum_le_card_nsmul _ _ (L*C.Q^k) ?_).trans ?_
  · intro A ha
    have hh := C.uniform ψ hψ A c H r t r' t' hv
    rw [← normalized,(mem_filter.mp ha).2] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L*C.Q^k)).trans_eq ?_
  change _ = L*N (R:=R)
  rw [C.sizeR,mul_left_comm,← pow_add,Nat.sub_add_cancel hk]

/-- Multiplying the prime-power estimates. Here f is the total internal
    degree, before division by the common axis length. -/
theorem internal_product {ι : Type} [Fintype ι] {S : ι → Type}
    [∀ i, CommRing (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (D : ∀ i, OddChain (S i)) (hv : ∀ i, 1 ≤ (D i).e)
    (ψ : ∀ i, AddChar (S i) ℂ) (hψ : ∀ i, (ψ i).IsPrimitive)
    (d : ι → ℕ) (hq : ∀ i, (D i).q = 3^(d i))
    (f : ℕ) (hf : f = ∑ i, d i * (D i).e) (A c H r t r' t' : ∀ i, S i) :
    (∏ i, localCorrelation (ψ i) (A i) (c i) (H i) (r i) (t i) (r' i) (t' i) /
      (D i).Q^((D i).v (A i))) ≤
    (∏ i, 16*((D i).e+1:ℝ)^3*(D i).loss (c i)) *
      Real.sqrt (Real.sqrt ((3:ℝ)^f)) / ((3:ℝ)^f)^2 := by
  have n : (∏ i, N (R:=S i)) = (3:ℝ)^f := by
    rw [hf,← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [(D i).sizeR,Q,hq,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  refine le_trans (prod_le_prod₀ (g:=fun i => 16*((D i).e+1:ℝ)^3*(D i).loss (c i) *
    Real.sqrt (Real.sqrt (N (R:=S i))) / (N (R:=S i))^2) ?_ ?_) ?_
  · intro i _
    have := (D i).posQ
    unfold localCorrelation
    positivity
  · intro i _
    rw [normalized]
    exact (D i).uniform (ψ i) (hψ i) (A i) (c i) (H i) (r i) (t i) (r' i) (t' i) (hv i)
  rw [prod_div_distrib,prod_mul_distrib,prod_pow,n,← Real.sqrt_prod univ (x:=fun i => Real.sqrt (N (R:=S i))) (fun _ _ => Real.sqrt_nonneg _),
    ← Real.sqrt_prod univ (x:=fun i => N (R:=S i)) (fun _ _ => posN.le),n]

end
end AffineShiftedStrip.Deletion
