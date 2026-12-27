module

public import Mathlib.Tactic.LinearCombination
public import CharTwoPadicLittlewoodNumberWalls.PlwApproximation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

variable {Θ : HahnSeries ℤ K} {P A B C : Polynomial K}

theorem deep_remove {Y : Polynomial K} (hy : Y ≠ 0) {d : ℤ}
    (h : Deep (atInfinity Y * Θ) d) : Deep Θ d := by
  unfold Deep at h
  rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero
    (infinity_ne_zero _ hy), infinity_order _ hy] at h
  have hn : (↑(-(Y.natDegree : ℤ)) : WithTop ℤ) ≤ 0 :=
    WithTop.coe_le_coe.mpr (by omega : -(Y.natDegree : ℤ) ≤ 0)
  exact h.trans ((add_le_add_left hn _).trans (zero_add _).le)

theorem residue_collision [Finite K] (M : Polynomial K) (hm : M ≠ 0)
    (X Y : ℕ → Polynomial K) (D : ℕ) :
    ∃ m n : ℕ, 2*m+D < n ∧ M ∣ Y n * X m - X n * Y m := by
  let r (Q : Polynomial K) : Polynomial.degreeLT K M.natDegree :=
    ⟨Q % M, Polynomial.mem_degreeLT.mpr
      ((Polynomial.degree_mod_lt Q hm).trans_le Polynomial.degree_le_natDegree)⟩
  let _ : Finite (Polynomial.degreeLT K M.natDegree) :=
    Finite.of_injective _ (Polynomial.degreeLTEquiv K M.natDegree).injective
  let g (n : ℕ) := (r (X n), r (Y n))
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber g
  have inf := Set.infinite_coe_iff.mp hv
  obtain ⟨m, hm', _⟩ := inf.exists_gt 0
  obtain ⟨n, hn, hl⟩ := inf.exists_gt (2*m+D)
  have eq : g n = g m := (show g n = v from hn).trans (show g m = v from hm').symm
  have ex : X n % M = X m % M := congrArg Subtype.val (congrArg Prod.fst eq)
  have ey : Y n % M = Y m % M := congrArg Subtype.val (congrArg Prod.snd eq)
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div] at ex ey
  refine ⟨m, n, hl, (Y n / M - Y m / M)*X m - (X n / M - X m / M)*Y m, ?_⟩
  linear_combination X m * ey - Y m * ex

theorem determinant_nonzero {m n D : ℕ} {U V X Y : Polynomial K}
    (hc : exponentBound P Θ D) (hu : U ≠ 0) (hy : Y ≠ 0) (hdeg : U.natDegree ≤ m)
    (hl : 2*m+D < n) (hn : Deep (atInfinity Y * Θ - atInfinity X) (n+1)) :
    Y*V-X*U ≠ 0 := by
  intro hz
  have eq : atInfinity Y * (atInfinity U * Θ - atInfinity V) =
      atInfinity U * (atInfinity Y * Θ - atInfinity X) := by
    have e := congrArg (atInfinity (K := K)) (sub_eq_zero.mp hz)
    rw [map_mul, map_mul] at e
    linear_combination -e
  have hh := (deep_poly U).mul hn
  rw [← eq] at hh
  have := approximation_bound hc hu (deep_remove hy hh)
  omega

theorem determinant_degree {m n : ℕ} {U V X Y : Polynomial K}
    (du : U.natDegree ≤ m) (dy : Y.natDegree ≤ n) (hl : m ≤ n)
    (hm : Deep (atInfinity U * Θ - atInfinity V) (m+1))
    (hn : Deep (atInfinity Y * Θ - atInfinity X) (n+1))
    (hz : Y*V-X*U ≠ 0) :
    ((Y*V-X*U).natDegree : ℤ) ≤ n - (m : ℤ) - 1 := by
  have e : atInfinity (Y*V-X*U) =
      atInfinity U * (atInfinity Y * Θ - atInfinity X) -
        atInfinity Y * (atInfinity U * Θ - atInfinity V) := by
    rw [map_sub, map_mul, map_mul]
    ring
  have hd : Deep (atInfinity (Y*V-X*U)) (-(n : ℤ)+m+1) := by
    rw [e]
    exact (((deep_poly U).mul hn).mono (by omega)).sub
      (((deep_poly Y).mul hm).mono (by omega))
  have := deep_poly_degree hz hd
  omega

theorem quadratic_identity {U V X Y : Polynomial K}
    (he : atInfinity A * Θ^2 + atInfinity B * Θ + atInfinity C = 0) :
    atInfinity (A*(Y*V-X*U)) * Θ -
      atInfinity (C*Y*U+X*(B*U+A*V)) =
    (atInfinity Y * Θ - atInfinity X) *
      (atInfinity A * (atInfinity U * Θ) + atInfinity B * atInfinity U +
        atInfinity A * atInfinity V) := by
  simp only [map_mul, map_add, map_sub]
  linear_combination -atInfinity Y * atInfinity U * he

theorem conjugate_estimate {U V : Polynomial K} {m : ℕ}
    (du : U.natDegree ≤ m)
    (hm : Deep (atInfinity U * Θ - atInfinity V) (m+1)) :
    Deep (atInfinity A * (atInfinity U * Θ) + atInfinity B * atInfinity U +
        atInfinity A * atInfinity V)
      (-(m : ℤ)-A.natDegree-B.natDegree-(-Θ.order).toNat) := by
  have hu := (deep_poly U).mul (deep_order Θ)
  have hv : Deep (atInfinity V) (-(m : ℤ)-(-Θ.order).toNat) := by
    have he := (hu.mono (show -(m : ℤ)-(-Θ.order).toNat ≤ _ by omega)).sub
      (hm.mono (by omega))
    rwa [sub_sub_cancel] at he
  exact ((((deep_poly A).mul hu).mono (by omega)).add
    (((deep_poly B).mul (deep_poly U)).mono (by omega))).add
      (((deep_poly A).mul hv).mono (by omega))

/-- Two approximants in the same residue class give a small determinant
divisible by an arbitrarily high power of P. No separability is required. -/
theorem quadratic_littlewood [Finite K] (hp : 0 < P.natDegree) (ha : A ≠ 0)
    (he : atInfinity A * Θ^2 + atInfinity B * Θ + atInfinity C = 0) (D : ℕ) :
    ¬ exponentBound P Θ D := by
  intro hc
  choose Y X hy hd ht using dirichlet Θ
  let r := 2*A.natDegree + B.natDegree + (-Θ.order).toNat + D + 1
  obtain ⟨m,n,hl,hdiv⟩ := residue_collision (P^r)
    (pow_ne_zero _ (positiveDegree_ne_zero hp)) X Y D
  have hz := determinant_nonzero (V := X m) hc (hy m) (hy n) (hd m) hl (ht n)
  have hv := determinant_degree (hd m) (hd n) (by omega) (ht m) (ht n) hz
  let Q := A*(Y n * X m - X n * Y m)
  have hq : Q ≠ 0 := mul_ne_zero ha hz
  have hdeg : Q.natDegree ≤ A.natDegree + (Y n * X m - X n * Y m).natDegree :=
    Polynomial.natDegree_mul_le
  have hf := FiniteMultiplicity.of_not_isUnit (Polynomial.not_isUnit_of_natDegree_pos P hp) hq
  have hr : r ≤ multiplicity P Q := hf.pow_dvd_iff_le_multiplicity.mp (dvd_mul_of_dvd_right hdiv A)
  have hrr := hr.trans (Nat.le_mul_of_pos_right _ hp)
  have hcj := conjugate_estimate (A := A) (B := B) (hd m) (ht m)
  have hdeep := (ht n).mul hcj
  rw [← quadratic_identity he] at hdeep
  have := approximation_bound hc hq hdeep
  unfold r at hrr
  omega

end Plw
