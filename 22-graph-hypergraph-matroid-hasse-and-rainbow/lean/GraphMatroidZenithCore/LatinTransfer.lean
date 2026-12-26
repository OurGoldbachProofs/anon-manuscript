import GraphMatroidZenithCore.LatinHoles
import GraphMatroidZenithCore.LatinReplace

/-! The two distinguished matchings are interchanged after translating by one. -/

noncomputable section
namespace GraphMatroidZenith
open Finset Matrix MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def latinRowsWeight (s : ℤ) (p : ℕ) (a : ι) (A : LatinBoard ι) :=
  ∏ i, latinRowBin s p a i (latinHere (latinDeg A i) i a)

def latinColsWeight (s : ℤ) (p : ℕ) (b d v : ι) (B : LatinBoard ι) :=
  ∏ j, latinColBin s p b d j (latinHere (latinCol B j) j v)

def latinPack (s : ℤ) (p : ℕ) (a b d u v : ι) (x : LatinTriple ι) : ℤ :=
  (latinMatrix ℤ x.1).adjugate u a * (latinMatrix ℤ x.2.1).adjugate v a *
    (latinRowsWeight s p a x.1 * latinColsWeight s p b d v x.2.1)

def latinTagged (s : ℤ) (p : ℕ) (a b d u v : ι) (x : LatinTriple ι)
    (σ τ : Equiv.Perm ι) : ℤ :=
  if latinHole a σ ≤ x.1 ∧ latinHole a τ ≤ x.2.1 then
    latinSign a u σ * latinSign a v τ *
      (latinEdgeProd s b (x.1-latinHole a σ) (x.2.1-latinHole a τ)).coeff (latinTarget p a b d)
  else 0

theorem latinPack_expand (s : ℤ) (p : ℕ) (a b d u v : ι) {x : LatinTriple ι}
    (hx : x ∈ latinAll ι) :
    latinPack s p a b d u v x = ∑ σ, ∑ τ, latinTagged s p a b d u v x σ τ := by
  have hs := latinTriple_small ((latinAll_mem _).mp hx)
  have hA : ∀ e, x.1 e ≤ 1 := fun e => by specialize hs e; omega
  have hB : ∀ e, x.2.1 e ≤ 1 := fun e => by specialize hs e; omega
  rw [latinPack,latinHole_adj hA,latinHole_adj hB,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro τ _
  unfold latinTagged
  by_cases hσ : latinHole a σ ≤ x.1
  · by_cases hτ : latinHole a τ ≤ x.2.1
    · by_cases ht : τ v = a
      · simp only [hσ,hτ, and_self,↓reduceIte,latinEdgeCoeff,latinHole_row hσ,
          latinHole_col hτ ht,latinRowsWeight,latinColsWeight]
      · simp [latinSign,ht]
    · simp [hτ]
  · simp [hσ]

theorem latinTag_slice (s : ℤ) (p : ℕ) (a b d u v : ι) (C : LatinBoard ι)
    (σ τ : Equiv.Perm ι) :
    (∑ x ∈ latinAll ι with x.2.2 = C, latinTagged s p a b d u v x σ τ) =
    latinSign a u σ * latinSign a v τ *
      (∑ x ∈ latinSlice (latinHole a σ) (latinHole a τ) C,
        latinEdgeProd s b (x.1-latinHole a σ) (x.2.1-latinHole a τ)).coeff (latinTarget p a b d) := by
  unfold latinTagged
  rw [← sum_filter,filter_filter,coeff_sum,Finset.mul_sum]
  rfl

theorem latinPack_slice (p : ℕ) (a b d : ι) (C : LatinBoard ι) :
    (∑ x ∈ latinAll ι with x.2.2 = C, latinPack 0 p a b d b d x) =
      ∑ x ∈ latinAll ι with x.2.2 = C, latinPack 1 p a b d d b x := by
  have he (s : ℤ) (u v : ι) :
      (∑ x ∈ latinAll ι with x.2.2 = C, latinPack s p a b d u v x) =
      ∑ σ, ∑ τ, ∑ x ∈ latinAll ι with x.2.2 = C, latinTagged s p a b d u v x σ τ := by
    calc
      _ = ∑ x ∈ latinAll ι with x.2.2 = C, ∑ σ, ∑ τ,
          latinTagged s p a b d u v x σ τ :=
        sum_congr rfl (fun _ hx => latinPack_expand _ _ _ _ _ _ _ (mem_filter.mp hx).1)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
  rw [he,he,sum_comm]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  rw [latinTag_slice,latinTag_slice,latinSlice_swap,mul_comm (latinSign a b τ)]

theorem latinTransfer (p : ℕ) (W : LatinBoard ι → ℤ) (a b d : ι) :
    (∑ x ∈ latinAll ι, W x.2.2 * latinPack 0 p a b d b d x) =
      ∑ x ∈ latinAll ι, W x.2.2 * latinPack 1 p a b d d b x := by
  let t := (latinAll ι).image (fun x => x.2.2)
  have hh : ∀ x ∈ latinAll ι, x.2.2 ∈ t := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to (g := fun x => x.2.2) hh]
  conv_rhs => rw [← sum_fiberwise_of_maps_to (g := fun x => x.2.2) hh]
  apply sum_congr rfl
  intro C _
  have he (s : ℤ) (u v : ι) :
      (∑ x ∈ latinAll ι with x.2.2 = C, W x.2.2 * latinPack s p a b d u v x) =
        W C * ∑ x ∈ latinAll ι with x.2.2 = C, latinPack s p a b d u v x := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  rw [he,he,latinPack_slice]

end GraphMatroidZenith
