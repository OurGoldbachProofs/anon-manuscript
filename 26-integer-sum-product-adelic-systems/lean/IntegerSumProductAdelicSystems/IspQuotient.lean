import IntegerSumProductAdelicSystems.IspDilation
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def signVector {d : ℕ} (a : Fin d → Fin 2) : Fin d → ℤ :=
  fun i => 2 * (a i).val - 1

def signBox (d : ℕ) := Finset.univ.image (signVector (d := d))

theorem sign_size (d : ℕ) : (signBox d).card = 2 ^ d := by
  have hi : Function.Injective (signVector (d := d)) := by
    intro a b h
    funext i
    have e := congrFun h i
    unfold signVector at e
    omega
  rw [signBox, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

theorem sign_values {d : ℕ} {x : Fin d → ℤ} (hx : x ∈ signBox d) (i : Fin d) :
    x i = 1 ∨ x i = -1 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  unfold signVector
  omega

theorem sign_integral {d : ℕ} {x : Fin d → ℤ} (hx : x ∈ signBox d) :
    x ^ 2 = 1 ∧ IsIntegral ℤ x := by
  have h : x ^ 2 = 1 := by
    funext i
    exact sq_eq_one_iff.mpr (sign_values hx i)
  exact ⟨h, IsIntegral.of_pow (by decide : 0 < 2) (h.symm ▸ isIntegral_one)⟩

theorem sign_product (d : ℕ) :
    pairs (signBox d) (signBox d) (· * ·) = signBox d := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_pairs.mp hz
    refine Finset.mem_image.mpr ⟨fun i => if x i = y i then 1 else 0, Finset.mem_univ _, ?_⟩
    funext i
    have h := sign_values hx i
    have k := sign_values hy i
    simp only [Pi.mul_apply, signVector]
    rcases h with h | h <;> rcases k with k | k <;> simp [h,k]
  · intro hz
    have ho : (1 : Fin d → ℤ) ∈ signBox d := by
      refine Finset.mem_image.mpr ⟨fun _ => 1, Finset.mem_univ _, ?_⟩
      funext i
      rfl
    exact mem_pairs.mpr ⟨z,hz,1,ho,mul_one z⟩

theorem sign_sum (d : ℕ) :
    (pairs (signBox d) (signBox d) (· + ·)).card = 3 ^ d := by
  let f := fun a : Fin d → Fin 3 => fun i => (2 : ℤ) * (a i).val - 2
  have hi : Function.Injective f := by
    intro a b h
    funext i
    have e := congrFun h i
    dsimp [f] at e
    omega
  have he : pairs (signBox d) (signBox d) (· + ·) = Finset.univ.image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_pairs.mp hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨fun i => ⟨(a i).val + (b i).val, by omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      dsimp [f, signVector]
      omega
    · intro hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      let b : Fin d → Fin 2 := fun i => ⟨min (a i).val 1, by omega⟩
      let c : Fin d → Fin 2 := fun i => ⟨(a i).val - 1, by omega⟩
      refine mem_pairs.mpr ⟨signVector b, Finset.mem_image_of_mem _ (Finset.mem_univ b),
        signVector c, Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
      funext i
      dsimp [f,b,c,signVector]
      omega
  rw [he, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

theorem sign_collapse {d : ℕ} (hd : 2 ≤ d) (f : (Fin d → ℤ) → ℤ)
    (hf : ∀ x ∈ signBox d, f x ^ 2 = 1) : ¬ Set.InjOn f ↑(signBox d) := by
  intro hi
  have h := Finset.card_le_card_of_injOn (t := {1,-1}) f (by
    intro x hx
    simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using
      (sq_eq_one_iff.mp (hf x hx))) hi
  have he := h.trans Finset.card_le_two
  rw [sign_size] at he
  exact (by decide : ¬ (2:ℕ)^2 ≤ 2) ((Nat.pow_le_pow_right (by decide) hd).trans he)

def axis {d : ℕ} (i : Fin d) : Fin d → ℤ := fun j => if j = i then 1 else 0

theorem integral_quotient (d : ℕ) :
    Function.Surjective (MvPolynomial.eval₂Hom (algebraMap ℤ (Fin d → ℤ)) axis :
      MvPolynomial (Fin d) ℤ →+* (Fin d → ℤ)) := by
  intro v
  refine ⟨∑ i, MvPolynomial.C (v i) * MvPolynomial.X i, ?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply, map_mul, MvPolynomial.eval₂Hom_C, Pi.mul_apply]
  simp [MvPolynomial.eval₂Hom, MvPolynomial.eval₂_X, axis]

theorem no_integer_root (d : ℕ) (hd : 2 ≤ d) (a : ℤ) : a ^ d ≠ 2 := by
  intro h
  have e : a.natAbs ^ d = 2 := (Int.natAbs_pow a d).symm.trans (congrArg Int.natAbs h)
  have he := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a.natAbs ^ d by rw [e])
  have hu : 2^2 ∣ a.natAbs ^ d :=
    dvd_trans (pow_dvd_pow_of_dvd he 2) (pow_dvd_pow _ hd)
  rw [e] at hu
  exact (by decide : ¬ (2:ℕ)^2 ∣ 2) hu

theorem kronecker_obstruction {ι : Type*} (v : ι → ℤ) (P : MvPolynomial ι ℤ)
    (d : ℕ) (hd : 2 ≤ d) :
    MvPolynomial.eval v (P ^ d) ≠ MvPolynomial.eval v (MvPolynomial.C 2) := by
  rw [map_pow, MvPolynomial.eval_C]
  exact no_integer_root d hd _

end IntegerSumProductAdelicSystems
