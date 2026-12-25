import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


variable {R : Type} [CommRing R]

def matrix (R : Type) [CommRing R] : Matrix (Fin 3) (Fin 2) R :=
  !![1,1; -1,0; 0,-1]

def minor (R : Type) [CommRing R] (i j : Fin 3) : R :=
  matrix R i 0 * matrix R j 1 - matrix R i 1 * matrix R j 0

theorem minors (R : Type) [CommRing R] :
    minor R 0 1 = 1 ∧ minor R 0 2 = -1 ∧ minor R 1 2 = 1 := by
  simp [minor,matrix]

theorem minorsUnits (R : Type) [CommRing R] :
    IsUnit (minor R 0 1) ∧ IsUnit (minor R 0 2) ∧ IsUnit (minor R 1 2) := by
  obtain ⟨h,k,l⟩ := minors R
  simp [h,k,l]

theorem eliminate (x y z w : Rˣ) (h : (x:R) + y = (z:R) + w)
    (k : (↑(x⁻¹):R) + ↑(y⁻¹) = ↑(z⁻¹) + ↑(w⁻¹)) :
    ((x:R) + y) * (↑z - ↑x) * (↑z - ↑y) = 0 := by
  have t : ((x:R) + y) * (↑z * ↑w) = ((z:R) + w) * (↑x * ↑y) := by
    have u := congrArg (fun a : R => a * ↑x * ↑y * ↑z * ↑w) k
    linear_combination u - (↑y * ↑z * (↑w:R)) * (x.inv_mul)
      - (↑x * ↑z * (↑w:R)) * (y.inv_mul)
      + (↑x * ↑y * (↑w:R)) * (z.inv_mul)
      + (↑x * ↑y * (↑z:R)) * (w.inv_mul)
  linear_combination -t + (↑x * ↑y - ((x:R)+y) * ↑z) * h

variable [Fintype R]

/-- Truncated valuation and sizes of the ideals in a finite chain ring. -/
structure Chain (R : Type) [CommRing R] [Fintype R] where
  q : ℕ
  e : ℕ
  hq : 0 < q
  size : Fintype.card R = q ^ e
  v : R → ℕ
  zero : v 0 = e
  mul : ∀ x y, v (x*y) = min e (v x + v y)
  count : ∀ i ≤ e, #{x : R | i ≤ v x} = q^(e-i)

namespace Chain
variable (C : Chain R)

def band (i j k : ℕ) : Finset (R × R × R) :=
  {t | i ≤ C.v (t.1+t.2.1) ∧ j ≤ C.v (t.2.2-t.1) ∧ k ≤ C.v (t.2.2-t.2.1)}

def locus [DecidableEq R] : Finset (R × R × R) :=
  {t | (t.1+t.2.1) * (t.2.2-t.1) * (t.2.2-t.2.1) = 0}

theorem boundTwo (s : Finset (R × R × R)) (f g : R × R × R → R)
    (hf : Function.Injective (fun t => (f t,g t,t.2.2)))
    (a b : ℕ) (ha : a ≤ C.e) (hb : b ≤ C.e) (hab : C.e ≤ a+b+C.e/3)
    (hs : ∀ t ∈ s, a ≤ C.v (f t) ∧ b ≤ C.v (g t)) :
    #s ≤ C.q^(2*C.e + C.e/3) := by
  have ht : #s ≤ #(({x : R | a ≤ C.v x} : Finset R) ×ˢ ({x : R | b ≤ C.v x} : Finset R) ×ˢ (univ : Finset R)) := by
    apply card_le_card_of_injOn (fun t => (f t,g t,t.2.2)) _ hf.injOn
    intro t h
    simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and,and_true]
    exact hs t h
  rw [card_product,card_product,card_univ,C.size,C.count a ha,C.count b hb,
    ← pow_add,← pow_add] at ht
  exact ht.trans (Nat.pow_le_pow_right C.hq (by omega))

theorem bandBound (i j k : ℕ) (h : i+j+k = C.e) :
    #(C.band i j k) ≤ C.q^(2*C.e+C.e/3) := by
  by_cases hi : i ≤ C.e/3
  · refine C.boundTwo _ (fun t => t.2.2-t.1) (fun t => t.2.2-t.2.1)
      ?_ j k (by omega) (by omega) (by omega) ?_
    · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h'
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨h₁,h₂,rfl⟩ := h'
      exact ⟨sub_right_inj.mp h₁,sub_right_inj.mp h₂,rfl⟩
    · exact fun _ ht => (mem_filter.mp ht).2.2
  by_cases hj : j ≤ C.e/3
  · refine C.boundTwo _ (fun t => t.1+t.2.1) (fun t => t.2.2-t.2.1)
      ?_ i k (by omega) (by omega) (by omega) ?_
    · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h'
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨h₁,h₂,rfl⟩ := h'
      have hy : y = b := sub_right_inj.mp h₂
      exact ⟨add_right_cancel (hy ▸ h₁),hy,rfl⟩
    · exact fun _ ht => ⟨(mem_filter.mp ht).2.1,(mem_filter.mp ht).2.2.2⟩
  refine C.boundTwo _ (fun t => t.1+t.2.1) (fun t => t.2.2-t.1)
    ?_ i j (by omega) (by omega) (by omega) ?_
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h'
    simp only [Prod.mk.injEq] at h' ⊢
    obtain ⟨h₁,h₂,rfl⟩ := h'
    have hx : x = a := sub_right_inj.mp h₂
    exact ⟨hx,add_left_cancel (hx ▸ h₁),rfl⟩
  · exact fun _ ht => ⟨(mem_filter.mp ht).2.1,(mem_filter.mp ht).2.2.1⟩

theorem countLocus [DecidableEq R] :
    #(locus (R:=R)) ≤ (C.e+2).choose 2 * C.q^(2*C.e+C.e/3) := by
  let s := fun i => (range (i+1)).biUnion fun j => C.band j (i-j) (C.e-i)
  have hs : locus (R:=R) ⊆ (range (C.e+1)).biUnion s := by
    intro t ht
    have h := congrArg C.v (mem_filter.mp ht).2
    rw [C.mul,C.mul,C.zero] at h
    let i := C.e - C.v (t.2.2-t.2.1)
    let j := min i (C.v (t.1+t.2.1))
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by unfold i; omega),?_⟩
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by unfold j; omega),?_⟩
    simp only [band,mem_filter,mem_univ,true_and]
    unfold j i
    omega
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have ids (n : ℕ) : ∑ i ∈ range (n+1), (i+1) = (n+2).choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [sum_range_succ,ih, Nat.choose_succ_succ (n+2) 1, Nat.choose_one_right, add_comm]
  rw [← ids, sum_mul]
  refine sum_le_sum fun i hi => card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul _ _ (C.q^(2*C.e+C.e/3)) ?_).trans (by simp)
  intro j hj
  apply C.bandBound
  simp only [mem_range] at hi hj
  omega

end Chain
end AffineShiftedStrip.Kloosterman
