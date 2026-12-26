import ThetaRay
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
noncomputable section

namespace PowerCover
open Finset Real

def weight (z : ℝ) (j : ℕ) : ℝ := z^j*(1-z)^(9-j)*(Nat.choose 9 j : ℝ)
def mix (z : ℝ) (p : ℕ → ℝ) := ∑ j ∈ range 10, weight z j * p j

theorem normalization (z : ℝ) : ∑ j ∈ range 10, weight z j = 1 := by
  unfold weight
  simpa using (add_pow z (1-z) 9).symm

theorem compare {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1)
    (p q : ℕ → ℝ) (hp : ∀ j < 10, q j < p j) : mix z q < mix z p := by
  have nn (i : ℕ) : 0 ≤ weight z i := by
    have : 0 ≤ 1-z := sub_nonneg.mpr hu
    unfold weight
    positivity
  have h : ∃ i ∈ range 10, 0 < weight z i := by
    by_contra! k
    have he := Finset.sum_nonpos k
    rw [normalization] at he
    norm_num at he
  obtain ⟨i,hi,hw⟩ := h
  exact sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hp j (mem_range.mp hj)).le (nn j))
    ⟨i,hi,mul_lt_mul_of_pos_left (hp i (mem_range.mp hi)) hw⟩

-- A lower control may be a positive combination of several independent prices.
theorem control {ι : Type} (S : Finset ι) (a b f c : ℝ) (w x y : ι → ℝ)
    (hf : 0 < f) (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, y i ≤ x i)
    (hp : c + ∑ i ∈ S, w i * x i ≤ f*a)
    (hr : f*b < c + ∑ i ∈ S, w i * y i) : b < a := by
  have h := sum_le_sum (s:=S) (fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (hw i hi))
  exact lt_of_mul_lt_mul_left (hr.trans_le ((add_le_add_right h c).trans hp)) hf.le

theorem panel {k h s M R c : ℝ} (p q : ℕ → ℝ)
    (hl : k ≤ s) (hr : s ≤ k+h) (hh : 0 < h) (hc : 0 < c)
    (lo : mix ((s-k)/h) p ≤ c*M) (hi : c*R ≤ mix ((s-k)/h) q)
    (hrow : ∀ j < 10, q j < p j) : R < M := by
  have hz := div_nonneg (sub_nonneg.mpr hl) hh.le
  have hu : (s-k)/h ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
  exact lt_of_mul_lt_mul_left (hi.trans_lt ((compare hz hu p q hrow).trans_le lo)) hc.le

theorem grid (s : ℝ) (n : ℕ) (hl : (n:ℝ) ≤ s) (hr : s < 18) :
    ∃ i : ℕ, n ≤ i ∧ i < 18 ∧ (i:ℝ) ≤ s ∧ s ≤ (i:ℝ)+1 := by
  have h : 0 ≤ s := le_trans (Nat.cast_nonneg n) hl
  exact ⟨⌊s⌋₊,Nat.le_floor hl,(Nat.floor_lt h).mpr (by norm_num; exact hr),
    Nat.floor_le h,(Nat.lt_floor_add_one s).le⟩

def region6 (u : ℕ) (x y : ℝ) : Prop :=
  match u with
  | 0 => 200 ≤ x ∧ 50 ≤ y ∧ ¬(365 ≤ x ∧ 326 ≤ y)
  | 1 => 365 ≤ x ∧ 326 ≤ y ∧ ¬(470 ≤ x ∧ 455 ≤ y)
  | 2 => 470 ≤ x ∧ 455 ≤ y ∧ ¬(494 ≤ x ∧ 480 ≤ y)
  | 3 => 494 ≤ x ∧ 480 ≤ y
  | 4 => 365 ≤ x ∧ 326 ≤ y
  | 5 => 275 ≤ x ∧ 5 ≤ y
  | _ => 200 ≤ x ∧ 30 ≤ y ∧ ¬(365 ≤ x ∧ 326 ≤ y)

def region7 (u : ℕ) (x y : ℝ) : Prop :=
  match u with
  | 0 => 275 ≤ x ∧ 5 ≤ y ∧ ¬(400 ≤ x ∧ 330 ≤ y)
  | 1 => 400 ≤ x ∧ 330 ≤ y ∧ ¬(505 ≤ x ∧ 475 ≤ y)
  | 2 => 505 ≤ x ∧ 475 ≤ y
  | _ => 275 ≤ x ∧ 5 ≤ y

theorem cells6 (x y : ℝ) (hx : 200 ≤ x) (hy : 50 ≤ y) :
    ∃ u : ℕ, u < 4 ∧ region6 u x y := by
  by_cases a : 365 ≤ x ∧ 326 ≤ y
  · by_cases b : 470 ≤ x ∧ 455 ≤ y
    · by_cases c : 494 ≤ x ∧ 480 ≤ y
      · exact ⟨3,by decide,c⟩
      exact ⟨2,by decide,b.1,b.2,c⟩
    exact ⟨1,by decide,a.1,a.2,b⟩
  exact ⟨0,by decide,hx,hy,a⟩

theorem cells7 (x y : ℝ) (hx : 275 ≤ x) (hy : 5 ≤ y) :
    ∃ u : ℕ, u < 3 ∧ region7 u x y := by
  by_cases a : 400 ≤ x ∧ 330 ≤ y
  · by_cases b : 505 ≤ x ∧ 475 ≤ y
    · exact ⟨2,by decide,b⟩
    exact ⟨1,by decide,a.1,a.2,b⟩
  exact ⟨0,by decide,hx,hy,a⟩

theorem tail {ι : Type} (x : ι → ℝ) {X Y s t D R W U : ℝ}
    (hx : ∀ i, 0 < x i) (hX : 0 < X) (hY : X ≤ Y) (ht : t ≤ s/X) (hs : 0 ≤ s)
    (htheta : HasSum (fun i => exp (t*(X-x i))) W)
    (hpower : HasSum (fun i => (Y/x i)^s) U)
    (hd : HasSum (fun i => (X-x i)*exp (t*(X-x i))) D)
    (h0 : 0 ≤ D) (hr : R < W) : R < U := by
  have l := hasSum_le (fun i => (ThetaRay.support (X-x i) t (s/X)).trans
    (ThetaRay.powerMinorant (hx i) hX hY hs)) (htheta.add (hd.mul_left (s/X-t))) hpower
  exact hr.trans_le ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht) h0)).trans l)

-- A panel is accepted only with both interpolation enclosures.
def Certified (s k h M R : ℝ) : Prop :=
  ∃ (c : ℝ) (p q : ℕ → ℝ), 0 < c ∧ mix ((s-k)/h) p ≤ c*M ∧
    c*R ≤ mix ((s-k)/h) q ∧ ∀ j < 10, q j < p j

theorem strict {s k h M R : ℝ} (e : Certified s k h M R)
    (a : k ≤ s) (b : s ≤ k+h) (t : 0 < h) : R < M := by
  obtain ⟨c,p,q,hc,lo,hi,H⟩ := e
  exact panel p q a b t hc lo hi H

theorem halves {s k M R : ℝ} (a : k ≤ s) (b : s ≤ k+1)
    (p : k ≤ s → s ≤ k+1/2 → Certified s k (1/2) M R)
    (q : k+1/2 ≤ s → s ≤ k+1 → Certified s (k+1/2) (1/2) M R) : R < M := by
  rcases le_total s (k+1/2) with e|e
  · exact strict (p a e) a e (by norm_num)
  exact strict (q e b) e (by linarith) (by norm_num)

end PowerCover

#print axioms PowerCover.normalization
#print axioms PowerCover.compare
#print axioms PowerCover.control
#print axioms PowerCover.panel
#print axioms PowerCover.grid
#print axioms PowerCover.cells6
#print axioms PowerCover.cells7
#print axioms PowerCover.tail
#print axioms PowerCover.strict
#print axioms PowerCover.halves
