import ZariskiCancellationCharZeroDimThree.ZczVUnit
import ZariskiCancellationCharZeroDimThree.ZczTInduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k : Type} [Field k]

/-- A section of the punctured family with denominator bounded by one
given power of the parameter. -/
def RealizedAt (f : kˣ → Cubic.Three k) (n : ℕ) : Prop :=
  ∃ a : R k, ∀ u : kˣ, atUnit k u a = (algebraMap k (Cubic.Three k) (u : k))^n * f u

theorem raise_order {f : kˣ → Cubic.Three k} {m n : ℕ}
    (hm : RealizedAt f m) (h : m ≤ n) : RealizedAt f n := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨a * P k ^ r, fun u => ?_⟩
  rw [map_mul, ha, map_pow, atUnit_P, pow_add, mul_right_comm]

theorem realize_sum {f g : kˣ → Cubic.Three k} {n : ℕ}
    (hf : RealizedAt f n) (hg : RealizedAt g n) : RealizedAt (fun u => f u + g u) n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun u => by rw [map_add, ha, hb, mul_add]⟩

theorem realize_product {f g : kˣ → Cubic.Three k} {m n : ℕ}
    (hf : RealizedAt f m) (hg : RealizedAt g n) : RealizedAt (fun u => f u * g u) (m+n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a*b, fun u => ?_⟩
  rw [map_mul, ha, hb, pow_add]
  ring

theorem realize_image (a : R k) : RealizedAt (fun u => atUnit k u a) 0 :=
  ⟨a, fun u => by rw [pow_zero, one_mul]⟩

theorem realize_zero (k : Type) [Field k] : RealizedAt (fun _ : kˣ => (0 : Cubic.Three k)) 0 :=
  ⟨0, fun _ => by rw [map_zero, mul_zero]⟩

theorem realize_base (a : Cubic.Three k) : ∃ n : ℕ, RealizedAt (fun _ => a) n := by
  refine inductionHyp k (Cubic.eqn k) (fun b => ∃ n : ℕ, RealizedAt (fun _ => b) n)
    ?_ ?_ ?_ ?_ a
  · intro c
    exact ⟨0, algebraMap k _ c, fun _ => by rw [AlgHom.commutes, pow_zero, one_mul]⟩
  · intro i
    fin_cases i
    · refine ⟨0, P k * X k, fun u => ?_⟩
      rw [map_mul, atUnit_P, atUnit_X, ← mul_assoc, parameter_inv, pow_zero]
      rfl
    · refine ⟨2, -Z k, fun u => ?_⟩
      rw [map_neg, atUnit_Z, Z₀]
      change -(_ * -Charts.coord (Cubic.eqn k) 1) = _ * Charts.coord (Cubic.eqn k) 1
      ring
    · exact ⟨0, Y k, fun u => by rw [atUnit_Y, pow_zero, one_mul]; rfl⟩
    · exact ⟨0, T k, fun u => by rw [atUnit_T, pow_zero, one_mul]; rfl⟩
  · rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, realize_sum (raise_order hm (le_max_left m n))
      (raise_order hn (le_max_right m n))⟩
  · rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, realize_product hm hn⟩

end ZariskiCancellationCharZeroDimThree.Rees
