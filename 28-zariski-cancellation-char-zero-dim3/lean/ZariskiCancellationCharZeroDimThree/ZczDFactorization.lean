import ZariskiCancellationCharZeroDimThree.ZczDAxis
import ZariskiCancellationCharZeroDimThree.ZczEDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

theorem x_irreducible (k : Type) [Field k] : Irreducible (x k) := by
  let : IsDomain (A₁ k) := surface_domain k 1
  refine ⟨x_nonunit k, ?_⟩
  intro a b h
  have hn : a*b ≠ 0 := h ▸ x_nonzero k
  have hx : a*b ∈ expFixed (shearX k) := by
    rw [← h, mem_expFixed, shearX, point_x (R := Polynomial (A₁ k))]
  obtain ⟨ha, hb⟩ := (expFixed_factorial (shearX_action k) hn).mp hx
  have he := congrArg (axis k) h
  rw [map_mul, axis_x] at he
  rcases Polynomial.irreducible_X.isUnit_or_isUnit he with h₁ | h₂
  · have hu := h₁.map (Polynomial.aeval (x k) : Polynomial k →ₐ[k] A₁ k)
    rw [axis_retraction ha] at hu
    exact Or.inl hu
  · have hu := h₂.map (Polynomial.aeval (x k) : Polynomial k →ₐ[k] A₁ k)
    rw [axis_retraction hb] at hu
    exact Or.inr hu

theorem x_not_prime (k : Type) [Field k] [NeZero (2 : k)] : ¬ Prime (x k) := by
  intro hp
  have hd : x k ∣ (z k - 1) * (z k + 1) := by
    refine ⟨y k, ?_⟩
    rw [quadric]
    ring
  rcases hp.dvd_or_dvd hd with hd | hd
  · let f : A₁ k →ₐ[k] k := point 0 0 (-1) (by simp)
    have he := map_dvd f hd
    unfold f at he
    rw [point_x, map_sub, point_z, map_one, zero_dvd_iff] at he
    exact (neg_ne_zero.mpr (two_ne_zero (α := k))) (by rw [← he]; ring)
  · have he := map_dvd (pole k) hd
    rw [pole, point_x, map_add, point_z, map_one, zero_dvd_iff] at he
    exact (two_ne_zero (α := k)) (by rw [← he]; ring)

theorem irreducible_constant {A : Type} [CommRing A] [IsDomain A]
    {a : A} (ha : Irreducible a) : Irreducible (Polynomial.C a) := by
  constructor
  · intro hu
    have he := hu.map (Polynomial.evalRingHom (0 : A))
    change IsUnit (Polynomial.eval 0 (Polynomial.C a)) at he
    rw [Polynomial.eval_C] at he
    exact ha.not_isUnit he
  · intro p q he
    have hn : p*q ≠ 0 := by
      rw [← he]
      exact fun hz => ha.ne_zero (Polynomial.C_injective (hz.trans (map_zero Polynomial.C).symm))
    have hd := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul (left_ne_zero_of_mul hn)
      (right_ne_zero_of_mul hn)] at hd
    obtain ⟨hp, hq⟩ := Nat.add_eq_zero_iff.mp hd.symm
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp, Polynomial.eq_C_of_natDegree_eq_zero hq] at he ⊢
    rw [← map_mul] at he
    exact (ha.isUnit_or_isUnit (Polynomial.C_injective he)).imp
      (fun hu => hu.map Polynomial.C) (fun hu => hu.map Polynomial.C)

end ZariskiCancellationCharZeroDimThree.Danielewski
