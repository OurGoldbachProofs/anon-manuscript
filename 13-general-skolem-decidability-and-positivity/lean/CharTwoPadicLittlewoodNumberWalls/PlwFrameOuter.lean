module

public import CharTwoPadicLittlewoodNumberWalls.PlwFrameTails

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! The outer frame in the convention of Adiceam, Nesharim and Lunnon. -/

namespace Plw

variable {K : Type*} [Field K] {S : ℤ → K} {n : ℤ} {d a b k : ℕ}

def edgeE (S : ℤ → K) (d : ℕ) (n : ℤ) (i : ℕ) : K := previous S d (n+i)
def edgeF (S : ℤ → K) (d : ℕ) (n : ℤ) (i : ℕ) : K := wall S (d+i) (n-1)
def edgeG (S : ℤ → K) (d : ℕ) (n : ℤ) (k i : ℕ) : K := wall S (d+(k+1-i)) (n+k+1+1)
def edgeH (S : ℤ → K) (d : ℕ) (n : ℤ) (k i : ℕ) : K := wall S (d+k+1+1) (n+↑(k+1-i))

def OuterLaw (S : ℤ → K) (d : ℕ) (n : ℤ) (k i : ℕ) : Prop :=
  ratio (edgeB S d n) * (edgeE S d n i / edgeA S d n i) +
    (-1 : K)^i * ratio (edgeA S d n) * (edgeF S d n i / edgeB S d n i) =
  ratio (edgeC S d n k) * (edgeH S d n k i / edgeD S d n k i) +
    (-1 : K)^i * ratio (edgeD S d n k) * (edgeG S d n k i / edgeC S d n k i)

theorem relation_first (S : ℤ → K) (d : ℕ) (n : ℤ) :
    relation S d n 0 = wall S d n := by
  rw [relation, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.val_zero,
    Nat.zero_add, pow_zero, one_mul]
  unfold wall
  congr 1
  ext i j
  simp [block]
  ring_nf

theorem runVanishes (h : TopRun S d n k) :
    VanishesBetween S (relation S d n) n (d+k+1) := by
  intro x hx hx'
  rw [show x = n + (↑(x-n).toNat : ℤ) by omega]
  exact residual_run h _ (by omega) (by omega)

theorem geometricStep {u : ℕ → K} (h : Geometric u k) (j : ℕ) (hj : j ≤ k) :
    u (j+1) = u j * ratio u := by
  rw [(h _ (by omega)).2, (h j (by omega)).2, pow_succ, mul_assoc]

theorem rightResidual (h : CappedRun S d n k) :
    response S (relation S d n) (n+↑(d+k+1)) * ratio (edgeC S d n k) =
      relation S d n (Fin.last d) := by
  have e := shiftedCofactor S (relation S d n) (n+k+1) d 0 le_rfl
  rw [Finset.sum_eq_single (Fin.last d)] at e
  · have g := geometricStep (geomRight h) k le_rfl
    simp only [edgeC, Nat.sub_self, Nat.add_zero, show k+1-k = 1 by omega] at g
    change (block S d (n+k+1)).adjugate (Fin.last d) (Fin.last d) *
      response S (relation S d n) (n+k+1-(0 : ℕ)+(Fin.last d).val) = _ at e
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last, pow_add,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
      show n + (k : ℤ) + 1 - (0 : ℕ) + d = n+↑(d+k+1) by omega] at e
    change wall S d (n+k+1) * _ = _ at e
    apply mul_left_cancel₀ h.2.2.2
    rw [mul_comm (response _ _ _), ← mul_assoc, ← g, e]
  · intro j _ hj
    have := Fin.val_lt_last hj
    change _ * response S (relation S d n) (n+k+1-(0 : ℕ)+j.val) = 0
    rw [runVanishes h.2.1 _ (by omega) (by omega), mul_zero]
  · simp

theorem outerAlgebra {A X Y Z P Q R T E F G H U V s t w : K} (ha : A ≠ 0)
    (hz : Z ≠ 0) (hx : X = A * Q) (hz' : Z = s * (A * P)) (hy : Y * R = Z)
    (hcompat : P * T = w * Q * R) (hu : s * U = -t * F) (hv : V = s * t * w * G)
    (h : Z * (A * H) + X * (A * V - Y * E) = Z * (-(Y * U))) :
    Q * E + t * P * F = R * H + t * T * G := by
  have ze : Z * U = -A * t * P * F := by
    rw [hz', mul_right_comm, hu]
    ring
  have ge : A * s * w * Q * R = Z * T := by
    rw [hz']
    linear_combination -A*s*hcompat
  rw [hx, hv] at h
  apply mul_left_cancel₀ (mul_ne_zero hz ha)
  linear_combination -R*h + (-A*Q*E+Z*U)*hy + A*t*G*ge + Z*ze

theorem relationLastNonzero (h : CappedRun S d n k) :
    relation S d n (Fin.last d) ≠ 0 := by
  rw [relation_last]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (by simpa [edgeA] using (geomTop h.1 h.2.1 1 (by omega)).1)

theorem outerInterior (h : CappedRun S d n k) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = k+1) : OuterLaw S d n k a := by
  have h₀ : relation S d n 0 ≠ 0 := by
    rw [relation_first]
    simpa [edgeA] using (geomTop h.1 h.2.1 0 (by omega)).1
  have hy := rightResidual h
  have hn : response S (relation S d n) (n+↑(d+k+1)) ≠ 0 :=
    left_ne_zero_of_mul (hy ▸ relationLastNonzero h)
  have ht := (geomTop h.1 h.2.1 a (by omega)).1
  have hl := (geomLeft h a (by omega)).1
  have hr := (geomRight h a (by omega)).1
  have hd := (geomBottom h a (by omega)).1
  have be : k+1-a = b := by omega
  unfold edgeC at hr
  unfold edgeD at hd
  rw [be, show n + (k : ℤ) + 1 = n+↑(a+b) by omega] at hr
  rw [be] at hd
  have eq := pairedResponse (runVanishes h.2.1) h₀ hn ha hb (by omega) ht hl hr hd
  have X : response S (relation S d n) n = relation S d n 0 * ratio (edgeB S d n) := by
    have c := residual_initial S d n 0 (Nat.zero_le _)
    rw [Nat.cast_zero, add_zero, ite_eq_left rfl] at c
    rw [relation_first]
    exact c.trans (geometricStep (geomLeft h) 0 (Nat.zero_le _))
  have Z : relation S d n (Fin.last d) =
      (-1 : K)^d * (relation S d n 0 * ratio (edgeA S d n)) := by
    rw [relation_first, relation_last]
    simpa [edgeA] using congrArg (fun x => (-1 : K)^d * x)
      (geometricStep (geomTop h.1 h.2.1) 0 (Nat.zero_le _))
  have U : (-1 : K)^d * response S (lastColumn S (d+a) n) (n-1) =
      -(-1 : K)^a * (edgeF S d n a / edgeB S d n a) := by
    rw [lastBefore _ _ (by omega), mul_div_assoc, ← mul_assoc, ← pow_add]
    have s : (-1 : K)^(d+(d+a-1)) = -(-1 : K)^a := by
      rw [show d+(d+a-1) = d+d+(a-1) by omega, pow_add, pow_add, ← mul_pow,
        neg_mul_neg, one_mul, one_pow, one_mul]
      conv_rhs => rw [show a = a-1+1 by omega, pow_succ]
      ring
    rw [s]
    rfl
  have V : response S (firstColumn S (d+b) (n+↑(a+b))) (n+↑(d+k+1)+b) =
      (-1 : K)^d * (-1)^a * (-1)^k * (edgeG S d n k a / edgeC S d n k a) := by
    rw [show n + ↑(d+k+1) + b = n + ↑(a+b) + ↑(d+b) by omega, firstAfter _ _ (by omega),
      mul_div_assoc, ← pow_add, ← pow_add, show d+a+k = d+b-1+(a+a) by omega,
      pow_add, pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
    unfold edgeG edgeC
    rw [be, show n + (k : ℤ) + 1 = n+↑(a+b) by omega]
  have final := outerAlgebra h₀ (relationLastNonzero h) X Z hy (ratioLaw h) U V eq
  unfold OuterLaw edgeH edgeD
  rw [be]
  exact final

end Plw
