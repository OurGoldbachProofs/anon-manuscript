import AffineShiftedStrip.SquareLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace AffineShiftedStrip.Deletion.OddChain
open Finset
noncomputable section

variable {R : Type} [CommRing R] [Fintype R]
  (C : OddChain R) (ψ : AddChar R ℂ)

theorem twist (hψ : ψ.IsPrimitive) (A : R) (h : C.v A < C.e) :
    ∃ d : R, C.e - C.v A - 1 ≤ C.v d ∧ ψ (A*d) ≠ 1 := by
  obtain ⟨p,hp⟩ := C.levels (C.e-C.v A-1) (by omega)
  have hne : A*p ≠ 0 := by rw [ne_eq,← C.detects,C.mul,hp]; omega
  by_contra! bad
  apply hψ hne
  ext y
  change ψ (A*p*y) = 1
  rw [mul_assoc]
  exact bad _ (by rw [C.mul,hp]; omega)

theorem invariant (G : R → ℂ) (s : Finset R) (a d : R) (hd : C.e ≤ 2*C.v d)
    (h : ∀ y ∈ s, C.e ≤ C.v d + C.v a + 2*C.v y) :
    B ψ G s (a+d) = B ψ G s a := by
  refine sum_congr rfl fun y hy => ?_
  have hz : d^2 = 0 := (C.detects _).mp (by rw [sq,C.mul]; omega)
  have hu : d*a*y^2 = 0 := by
    rw [← C.detects,sq,C.mul,C.mul,C.mul]
    have := h y hy
    omega
  have he : -((a+d)^2)*y^2 = -(a^2)*y^2 := by
    linear_combination -(y^2)*hz - 2*hu
  rw [he]

theorem vanishes (hψ : ψ.IsPrimitive) (A : R) (h : 2*C.v A + 2 ≤ C.e)
    (s T : Finset R) (F G : R → ℂ)
    (stable : ∀ a ∈ T, ∀ d, C.v A < C.v d → a+d ∈ T)
    (highPair : ∀ a ∈ T, ∀ y ∈ s, C.v A < C.v a + 2*C.v y) :
    corr ψ A T (B ψ F s) (B ψ G s) = 0 := by
  obtain ⟨d,hd,hn⟩ := C.twist ψ hψ A (by omega)
  have eq : ψ (A*d)*corr ψ A T (B ψ F s) (B ψ G s) = corr ψ A T (B ψ F s) (B ψ G s) := by
    unfold corr
    rw [mul_sum]
    refine sum_bij' (fun a _ => a+d) (fun a _ => a+ -d)
      (fun a ha => stable a ha d (by omega)) ?_ (by intros; abel) (by intros; abel) ?_
    · intro a ha
      apply stable a ha
      have hb := C.diff 0 d
      rw [C.zero,zero_sub] at hb
      omega
    intro a ha
    have hg (g : R → ℂ) := C.invariant ψ g s a d (by omega) (by
      intro y hy
      have := highPair a ha y hy
      omega)
    rw [hg F,hg G,mul_add,AddChar.map_add_eq_mul]
    ring
  by_contra hne
  exact hn (mul_right_cancel₀ hne (eq.trans (one_mul _).symm))

theorem vanishes_deep (hψ : ψ.IsPrimitive) (A : R) (h : 2*C.v A + 2 ≤ C.e)
    (F G : R → ℂ) :
    corr ψ A (C.deep (C.v A)) (B ψ F univ) (B ψ G univ) = 0 := by
  refine C.vanishes ψ hψ A h _ _ F G ?_ ?_
  · intro a ha d hd
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (lt_min (mem_filter.mp ha).2 hd)
      (C.plus a d)⟩
  exact fun _ ha _ _ => Nat.lt_add_right _ (mem_filter.mp ha).2

theorem vanishes_high (hψ : ψ.IsPrimitive) (A : R) (h : 2*C.v A + 2 ≤ C.e)
    (F G : R → ℂ) (t w : ℕ) (ht : t ≤ C.v A) (hw : C.v A < t+2*(w+1)) :
    corr ψ A (C.layer t) (B ψ F (C.high w)) (B ψ G (C.high w)) = 0 := by
  refine C.vanishes ψ hψ A h _ _ F G ?_ ?_
  · intro a ha d hd
    have eq := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,(C.shift_val (show C.v a < C.v d by omega)).trans eq⟩
  intro a ha y hy
  have := (mem_filter.mp hy).2
  rw [(mem_filter.mp ha).2]
  omega

theorem decompose (hψ : ψ.IsPrimitive) (A : R) (h : 2*C.v A + 2 ≤ C.e)
    (F G : R → ℂ) :
    corr ψ A univ (B ψ F univ) (B ψ G univ) =
    ∑ t ∈ range (C.v A + 1), corr ψ A (C.layer t) (B ψ F univ) (B ψ G univ) := by
  have split : corr ψ A univ (B ψ F univ) (B ψ G univ) =
      corr ψ A (C.low (C.v A)) (B ψ F univ) (B ψ G univ) +
      corr ψ A (C.deep (C.v A)) (B ψ F univ) (B ψ G univ) := by
    simp only [corr,low,deep,← not_le]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [split,C.vanishes_deep ψ hψ A h F G,add_zero]
  unfold corr
  rw [← sum_fiberwise_of_maps_to (s:=C.low (C.v A)) (g:=C.v) (t:=range (C.v A+1))
    (fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2))]
  refine sum_congr rfl fun t ht => ?_
  have h₁ := mem_range.mp ht
  congr 1
  ext x
  simp only [low,layer,mem_filter,mem_univ,true_and]
  omega

theorem split_layer (hψ : ψ.IsPrimitive) (A : R) (h : 2*C.v A + 2 ≤ C.e)
    (F G : R → ℂ) (t w : ℕ) (ht : t ≤ C.v A) (hw : C.v A < t+2*(w+1)) :
    corr ψ A (C.layer t) (B ψ F univ) (B ψ G univ) =
    corr ψ A (C.layer t) (B ψ F (C.low w)) (B ψ G univ) +
    corr ψ A (C.layer t) (B ψ F (C.high w)) (B ψ G (C.low w)) := by
  have he (g : R → ℂ) (a : R) : B ψ g univ a = B ψ g (C.low w) a + B ψ g (C.high w) a := by
    simp only [B,packet,low,high,← not_le]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [← add_zero (_ + _),← C.vanishes_high ψ hψ A h F G t w ht hw]
  simp only [corr,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [he F,he G,map_add]
  ring

end
end AffineShiftedStrip.Deletion.OddChain
