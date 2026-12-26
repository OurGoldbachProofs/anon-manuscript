import E6MomentLift
import PricingAA
import PricingAB
import PricingAC
import PricingAD
import PricingAE
import PricingAF
import PricingOA
import PricingOB
import PricingOC

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
noncomputable section
namespace E6RowSums
open E6Orbit E6WindowChain BlockPricing

def cap : ℝ := 152936050498/10^10

def outer {w : List Int} {a b : Int} {m : List Block} (_ : outside w a b m = true) :=
  price w (2*(a+b)) (cost (m.headD []))

def inner {w : List (List Int)} {a n b : Int} {m : List Block} (_ : marked w a n b m = true) :=
  price (w.headD []) (2*a+n*b) ((m.map cost).sum)

theorem outerPrice {w : List Int} {a b : Int} {m : List Block}
    (p : outside w a b m = true) : threshold < outer p := by
  unfold outer
  simp only [outside,Bool.and_eq_true,decide_eq_true_eq] at p
  exact p.2

theorem innerPrice {w : List (List Int)} {a n b : Int} {m : List Block}
    (p : marked w a n b m = true) : threshold < inner p := by
  unfold inner
  simp only [marked,Bool.and_eq_true,decide_eq_true_eq] at p
  exact p.2

-- The two copies of V give separate colours. Terms outside the relevant sets
-- are zero. Comparison, Fourier summation and the quadratic bound are inputs.
structure Data (M : Set V) (p : Int) where
  a : V ⊕ V → ℝ
  g : V ⊕ V → ℝ
  z : V ⊕ V → ℝ
  v : V ⊕ V → ℝ
  A : ℝ
  G : ℝ
  Z : ℝ
  B : ℝ
  costBound : ℝ
  feeFloor : ℝ
  residual : ∀ i, g i + v i ≤ a i + z i
  target : HasSum a A
  poisson : HasSum g G
  correction : HasSum z Z
  fees : HasSum v B
  quadratic : Z ≤ costBound
  charge : feeFloor ≤ B
  account : (p:ℝ) = (3/4+G+feeFloor-costBound)*10^26*314159265358^4
  mellin : Real.pi^4*(3/4+A) ≤ 6*energy M

theorem above {M : Set V} {p : Int} (hp : threshold < p)
    (d : Nonempty (Data M p)) : cap < energy M := by
  obtain ⟨d⟩ := d
  have u := hasSum_le d.residual (d.poisson.add d.fees) (d.target.add d.correction)
  have k : (152936050498:ℝ)*6*10^60 < p := by
    unfold threshold at hp
    exact_mod_cast hp
  rw [d.account] at k
  have v : 152936050498*6*(10:ℝ)^60 < (3/4+d.A)*10^26*314159265358^4 := by
    linarith only [k,u,d.quadratic,d.charge]
  have pos : 0 ≤ 3/4+d.A := by linarith only [v]
  have low : (314159265358:ℝ) ≤ 10^11*Real.pi := by linarith only [Real.pi_gt_d20]
  have le := pow_le_pow_left₀ (by norm_num) low 4
  unfold cap
  linarith only [v,mul_le_mul_of_nonneg_right le pos,d.mellin]

structure Inputs (M : Set V) (x y : ℝ) : Prop where
  o0 : 0 ≤ x → 0 ≤ y → x < 365 → Nonempty (Data M (outer PricingOA.pass0))
  o1 : 0 ≤ x → 0 ≤ y → y < 326 → Nonempty (Data M (outer PricingOA.pass1))
  o2 : 365 ≤ x → 326 ≤ y → y < 327 → Nonempty (Data M (outer PricingOA.pass2))
  o3 : 365 ≤ x → 327 ≤ y → y < 357 → Nonempty (Data M (outer PricingOA.pass3))
  o4 : 365 ≤ x → 357 ≤ y → x < 395 → Nonempty (Data M (outer PricingOA.pass4))
  o5 : 395 ≤ x → 357 ≤ y → y < 380 → Nonempty (Data M (outer PricingOB.pass5))
  o6 : 395 ≤ x → 380 ≤ y → x < 430 → Nonempty (Data M (outer PricingOB.pass6))
  o7 : 430 ≤ x → 371 ≤ y → y < 398 → Nonempty (Data M (outer PricingOB.pass7))
  o8 : 430 ≤ x → 398 ≤ y → y < 432 → Nonempty (Data M (outer PricingOB.pass8))
  o9 : 430 ≤ x → 430 ≤ y → x < 460 → Nonempty (Data M (outer PricingOB.pass9))
  o10 : 460 ≤ x → 430 ≤ y → y < 455 → Nonempty (Data M (outer PricingOC.pass10))
  o11 : 460 ≤ x → 455 ≤ y → x < 470 → Nonempty (Data M (outer PricingOC.pass11))
  a0 : 470 ≤ x → 455 ≤ y → x < 483 → Nonempty (Data M (inner PricingAA.pass0))
  a1 : 483 ≤ x → 455 ≤ y → y < 472 → Nonempty (Data M (inner PricingAA.pass1))
  a2 : 483 ≤ x → 472 ≤ y → x < 490 → Nonempty (Data M (inner PricingAA.pass2))
  a3 : 490 ≤ x → 472 ≤ y → y < 476 → Nonempty (Data M (inner PricingAA.pass3))
  a4 : 490 ≤ x → 476 ≤ y → x < 492 → Nonempty (Data M (inner PricingAA.pass4))
  a5 : 492 ≤ x → 476 ≤ y → x < 494 → Nonempty (Data M (inner PricingAB.pass5))
  a6 : 494 ≤ x → 476 ≤ y → y < 478 → Nonempty (Data M (inner PricingAB.pass6))
  a7 : 494 ≤ x → 478 ≤ y → y < 480 → Nonempty (Data M (inner PricingAB.pass7))
  a8 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 570 ≤ length v → length v ≤ 580 → Nonempty (Data M (inner PricingAB.pass8))
  a9 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 580 ≤ length v → length v ≤ 620 → Nonempty (Data M (inner PricingAB.pass9))
  a10 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 620 ≤ length v → length v ≤ 670 → Nonempty (Data M (inner PricingAC.pass10))
  a11 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 670 ≤ length v → length v ≤ 720 → Nonempty (Data M (inner PricingAC.pass11))
  a12 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 720 ≤ length v → length v ≤ 760 → Nonempty (Data M (inner PricingAC.pass12))
  a13 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 760 ≤ length v → length v ≤ 790 → Nonempty (Data M (inner PricingAC.pass13))
  a14 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 790 ≤ length v → length v ≤ 810 → Nonempty (Data M (inner PricingAC.pass14))
  a15 : 490 ≤ x → 476 ≤ y → ∀ v ∈ M, v ≠ 0 → 810 ≤ length v → length v ≤ 820 → Nonempty (Data M (inner PricingAD.pass15))
  a16 : 490 ≤ x → 476 ≤ y → hole M 570 820 → x ≤ 570 → (cut M 570).ncard ≤ 70 → Nonempty (Data M (inner PricingAD.pass16))
  a17 : 490 ≤ x → 476 ≤ y → hole M 570 820 → x ≤ 570 → 74 ≤ (cut M 570).ncard → Nonempty (Data M (inner PricingAD.pass17))
  a18 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 565 ≤ length v → length v ≤ 570 → Nonempty (Data M (inner PricingAD.pass18))
  a19 : 494 ≤ x → 476 ≤ y → hole M 570 820 → ∀ v ∈ M, v ≠ 0 → 820 ≤ length v → length v ≤ 834 → Nonempty (Data M (inner PricingAD.pass19))
  a20 : 494 ≤ x → 476 ≤ y → hole M 570 820 → ∀ v ∈ M, v ≠ 0 → 834 ≤ length v → length v ≤ 844 → Nonempty (Data M (inner PricingAE.pass20))
  a21 : 494 ≤ x → 476 ≤ y → hole M 570 820 → ∀ v ∈ M, v ≠ 0 → 844 ≤ length v → length v ≤ 850 → Nonempty (Data M (inner PricingAE.pass21))
  a22 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 850 ≤ length v → length v ≤ 860 → Nonempty (Data M (inner PricingAE.pass22))
  a23 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 860 ≤ length v → length v ≤ 865 → Nonempty (Data M (inner PricingAE.pass23))
  a24 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 865 ≤ length v → length v ≤ 870 → Nonempty (Data M (inner PricingAE.pass24))
  a25 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 870 ≤ length v → length v ≤ 875 → Nonempty (Data M (inner PricingAF.pass25))
  a26 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 563 ≤ length v → length v ≤ 565 → Nonempty (Data M (inner PricingAF.pass26))
  a27 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 562 ≤ length v → length v ≤ 563 → Nonempty (Data M (inner PricingAF.pass27))
  a28 : 494 ≤ x → 480 ≤ y → hole M 565 875 → (cut M 565).ncard = 72 → ∀ v ∈ M, v ≠ 0 → 875 ≤ length v → length v ≤ 878 → Nonempty (Data M (inner PricingAF.pass28))

theorem prices {M : Set V} {x y : ℝ} (p : Inputs M x y) : Prices M x y cap where
  o0 := fun h0 h1 h2 => above (outerPrice PricingOA.pass0) (p.o0 h0 h1 h2)
  o1 := fun h0 h1 h2 => above (outerPrice PricingOA.pass1) (p.o1 h0 h1 h2)
  o2 := fun h0 h1 h2 => above (outerPrice PricingOA.pass2) (p.o2 h0 h1 h2)
  o3 := fun h0 h1 h2 => above (outerPrice PricingOA.pass3) (p.o3 h0 h1 h2)
  o4 := fun h0 h1 h2 => above (outerPrice PricingOA.pass4) (p.o4 h0 h1 h2)
  o5 := fun h0 h1 h2 => above (outerPrice PricingOB.pass5) (p.o5 h0 h1 h2)
  o6 := fun h0 h1 h2 => above (outerPrice PricingOB.pass6) (p.o6 h0 h1 h2)
  o7 := fun h0 h1 h2 => above (outerPrice PricingOB.pass7) (p.o7 h0 h1 h2)
  o8 := fun h0 h1 h2 => above (outerPrice PricingOB.pass8) (p.o8 h0 h1 h2)
  o9 := fun h0 h1 h2 => above (outerPrice PricingOB.pass9) (p.o9 h0 h1 h2)
  o10 := fun h0 h1 h2 => above (outerPrice PricingOC.pass10) (p.o10 h0 h1 h2)
  o11 := fun h0 h1 h2 => above (outerPrice PricingOC.pass11) (p.o11 h0 h1 h2)
  a0 := fun h0 h1 h2 => above (innerPrice PricingAA.pass0) (p.a0 h0 h1 h2)
  a1 := fun h0 h1 h2 => above (innerPrice PricingAA.pass1) (p.a1 h0 h1 h2)
  a2 := fun h0 h1 h2 => above (innerPrice PricingAA.pass2) (p.a2 h0 h1 h2)
  a3 := fun h0 h1 h2 => above (innerPrice PricingAA.pass3) (p.a3 h0 h1 h2)
  a4 := fun h0 h1 h2 => above (innerPrice PricingAA.pass4) (p.a4 h0 h1 h2)
  a5 := fun h0 h1 h2 => above (innerPrice PricingAB.pass5) (p.a5 h0 h1 h2)
  a6 := fun h0 h1 h2 => above (innerPrice PricingAB.pass6) (p.a6 h0 h1 h2)
  a7 := fun h0 h1 h2 => above (innerPrice PricingAB.pass7) (p.a7 h0 h1 h2)
  a8 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAB.pass8) (p.a8 h0 h1 h2 h3 h4 h5 h6)
  a9 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAB.pass9) (p.a9 h0 h1 h2 h3 h4 h5 h6)
  a10 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAC.pass10) (p.a10 h0 h1 h2 h3 h4 h5 h6)
  a11 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAC.pass11) (p.a11 h0 h1 h2 h3 h4 h5 h6)
  a12 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAC.pass12) (p.a12 h0 h1 h2 h3 h4 h5 h6)
  a13 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAC.pass13) (p.a13 h0 h1 h2 h3 h4 h5 h6)
  a14 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAC.pass14) (p.a14 h0 h1 h2 h3 h4 h5 h6)
  a15 := fun h0 h1 h2 h3 h4 h5 h6 => above (innerPrice PricingAD.pass15) (p.a15 h0 h1 h2 h3 h4 h5 h6)
  a16 := fun h0 h1 h2 h3 h4 => above (innerPrice PricingAD.pass16) (p.a16 h0 h1 h2 h3 h4)
  a17 := fun h0 h1 h2 h3 h4 => above (innerPrice PricingAD.pass17) (p.a17 h0 h1 h2 h3 h4)
  a18 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAD.pass18) (p.a18 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  a19 := fun h0 h1 h2 h3 h4 h5 h6 h7 => above (innerPrice PricingAD.pass19) (p.a19 h0 h1 h2 h3 h4 h5 h6 h7)
  a20 := fun h0 h1 h2 h3 h4 h5 h6 h7 => above (innerPrice PricingAE.pass20) (p.a20 h0 h1 h2 h3 h4 h5 h6 h7)
  a21 := fun h0 h1 h2 h3 h4 h5 h6 h7 => above (innerPrice PricingAE.pass21) (p.a21 h0 h1 h2 h3 h4 h5 h6 h7)
  a22 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAE.pass22) (p.a22 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  a23 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAE.pass23) (p.a23 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  a24 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAE.pass24) (p.a24 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  a25 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAF.pass25) (p.a25 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  a26 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAF.pass26) (p.a26 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  a27 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAF.pass27) (p.a27 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  a28 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 => above (innerPrice PricingAF.pass28) (p.a28 h0 h1 h2 h3 h4 h5 h6 h7 h8)

theorem equalityFromSums (R M : Set V) (hp : 0 < energy R) (x y : ℝ)
    (P : Inputs M x y) (hcap : energy R ≤ cap)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : ∀ v ∈ M, v ≠ 0 → x ≤ length v)
    (hw : ∃ v ∈ M, v ≠ 0 ∧ length v = x) (hs : x < 820)
    (hn : Even (cut M 570).ncard)
    (system : window M → ContactData)
    (geom : ∀ w : window M, (system w).parts = [(36,20)] →
      Nonempty (E6MomentLift.Input R M)) :
    energy R ≤ energy M ∧ (energy M = energy R ↔ orbit R M) :=
  E6MomentLift.orbitFromRows R M hp x y cap (prices P) hcap hx hy hm hw hs hn system geom

end E6RowSums

#print axioms E6RowSums.outerPrice
#print axioms E6RowSums.innerPrice
#print axioms E6RowSums.above
#print axioms E6RowSums.prices
#print axioms E6RowSums.equalityFromSums
