import CentralSimpleAlgebrasAndCubics.CasselsGood
import CentralSimpleAlgebrasAndCubics.EisenWildInvariant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Eisen

abbrev CasselsAdeles := ∀ p : ℕ, [Fact p.Prime] → LocalPoint p 5 9 10 12

theorem cassels_adeles : Nonempty CasselsAdeles := by
  have h (p : ℕ) [Fact p.Prime] : Nonempty (LocalPoint p 5 9 10 12) := by
    apply LocalPoint.of_soluble
    simpa only [Int.cast_ofNat] using cassels_padic p
  exact ⟨fun p _ => Classical.choice (h p)⟩

def divideChart (x : E) : E :=
  ⟨(2*x.im-x.re)/3,(x.im-2*x.re)/3⟩

lemma divideChart_mul (z : E) : divideChart ((1+2*w)*z) = z := by
  apply QuadraticAlgebra.ext <;> simp [divideChart,w,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> omega

noncomputable def sampleChart {p : ℕ} [Fact p.Prime] (P : LocalPoint p 5 9 10 12)
    (n : ℕ) : E := chart (approx n P.x) (approx n P.y) (approx n P.z) (approx n P.t)

noncomputable def cgTame (P : LocalPoint 2 5 9 10 12) (n : ℕ) : ZMod 3 :=
  inverseThird (reduce w) (reduce (sampleChart P n))

noncomputable def cgWild (P : LocalPoint 3 5 9 10 12) (n : ℕ) : ZMod 3 :=
  Wild.character (divideChart (sampleChart P n))

theorem cassels_tame (P : LocalPoint 2 5 9 10 12) {n : ℕ} (hn : 3 ≤ n) :
    cgTame P n = 0 := by
  have he : reduce (sampleChart P n) = 1 := (cassels_two_value P n hn).1
  simp [cgTame,he,inverseThird]

theorem cassels_wild (P : LocalPoint 3 5 9 10 12) {n : ℕ} (hn : 3 ≤ n) :
    cgWild P n = 1 ∧
      ¬∃ a b c : E, ninth (divideChart (sampleChart P n)) = ninth (Wild.N a b c) := by
  obtain ⟨_,z,hz,_,hr,hi⟩ := cassels_three_value P n hn
  have hp : sampleChart P n = (1+2*w)*z := hz
  rw [cgWild,hp,divideChart_mul]
  exact Wild.chartObstruction z hr hi

noncomputable def casselsLocalSum (P : CasselsAdeles) (n : ℕ) : AddCircle (1:ℚ) :=
  Window.fraction 3 (cgTame (P 2) n + cgWild (P 3) n)

theorem casselsLocalSum_circle (P : CasselsAdeles) {n : ℕ} (hn : 3 ≤ n) :
    casselsLocalSum P n = ↑(1/3:ℚ) ∧ casselsLocalSum P n ≠ 0 := by
  rw [casselsLocalSum,cassels_tame _ hn,(cassels_wild _ hn).1,zero_add]
  constructor
  · rw [Window.fraction_val,show (1:ZMod 3).val=1 from rfl,Nat.cast_one,Nat.cast_ofNat]
  · rw [ne_eq,map_eq_zero_iff _ (Window.fraction_injective 3)]
    exact one_ne_zero

theorem diagonal_sum_zero {z : E} (b : Balanced 18 z) (h₂ : reduce z ≠ 0)
    (h₃ : ramified z ≠ 0) :
    inverseThird (reduce w) (reduce z) + Wild.character z = 0 := by
  obtain ⟨i,j,a,hi,hj⟩ := ray_of_balanced z
    (fun h => h₂ (by rw [h,map_zero])) b h₃ h₂
  rw [Wild.rayValue z h₃ a i j hj,hi]
  have hw : reduce w ^ 3 = 1 := by rw [← map_pow,w_cube,map_one]
  have hr : IsPrimitiveRoot (reduce w) 3 := by
    rw [← orderOf_eq_prime hw reduce_w]
    exact IsPrimitiveRoot.orderOf _
  have hp := inverseThird_spec hr (s := reduce w ^ i)
    (by rw [← pow_mul,mul_comm,pow_mul,hw,one_pow])
  rw [← pow_add,hr.pow_eq_one_iff_dvd] at hp
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_zero_iff _ 3).mpr hp

theorem cassels_obstruction :
    Nonempty CasselsAdeles ∧
    (∀ P : CasselsAdeles, ∀ n ≥ 3, casselsLocalSum P n = ↑(1/3:ℚ) ∧
      casselsLocalSum P n ≠ 0) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → p ≠ 3 → ∀ P : LocalPoint p 5 9 10 12,
      Harmless 18 (cgFirst P) (cgSecond P)) ∧ ¬ Soluble (5:ℚ) 9 10 12 := by
  refine ⟨cassels_adeles,fun P _ hn => casselsLocalSum_circle P hn,
    fun _ _ ht hp P => cassels_good hp ht P,?_⟩
  intro h
  obtain ⟨x,y,z,t,Z,he,hp,hg,h2,hr,hi⟩ := cassels_primitive h
  obtain ⟨h3,hv⟩ := Wild.chart_one Z hr hi
  have eq := diagonal_sum_zero (chart_balanced he hp hg) (h2.trans_ne one_ne_zero) h3
  simp [h2,hv,inverseThird] at eq

end Cubic
end CentralSimpleAlgebrasAndCubics
