import CondensedApex.LowerPlanes

/-! Explicit four-term decompositions attaining the competing local prices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
namespace CondensedApex.Rigidity
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Matrix Finset

def wt (a : ℝ) (u : Vec) (i : I) := if i = 0 then high a u else solo u i
def price (a : ℝ) (u x : Vec) := ∑ i, wt a u i * |x i|
def point (i : I) : Vec := fun j => if j = i then 1 else 0
def other (i : I) : Vec := fun j => if j = 0 ∨ j = i then 0 else 1
def alternating (i : I) : Vec :=
  fun j => if j = 0 ∨ j = i then 0 else if (j : ℕ) = (i : ℕ)%3+1 then 1 else -1
def difference (i : I) : Vec := fun j => if j = 0 then 1 else if j = i then -1 else 0

def attain (a : ℝ) (u v : Vec) (z : ℝ) :=
  ∃ x y : I → Vec, frame x y ∧
    (∑ i, root (price a u (x i)*price a v (y i))) = z

lemma pair_frame (i : I) (hi : i ≠ 0) :
    frame ![point 0,point i,other i,alternating i]
      ![H 0,H i,difference i,alternating i] := by
  intro j k
  have hix := (by decide : ∀ l : I, l ≠ 0 → l = 1 ∨ l = 2 ∨ l = 3) i hi
  rcases hix with rfl|rfl|rfl <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_four,H,point,other,alternating,difference]

lemma pivot_frame :
    frame ![H 0,point 1,point 2,point 3]
      ![H 0,(-2:ℝ) • other 1,(-2:ℝ) • other 2,(-2:ℝ) • other 3] := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_four,H,point,other]

variable {a t z : ℝ} {u v : Vec}

lemma point_price (a : ℝ) (u : Vec) (i : I) : price a u (point i) = wt a u i := by
  simp [price,point,apply_ite abs]

lemma full_price (a : ℝ) (u : Vec) (i : I) : price a u (H i) = normSq a u := by
  simp only [price,absH,mul_one,Fin.sum_univ_four]
  norm_num [normSq,wt]

lemma other_price (a : ℝ) (u : Vec) (i : I) (hi : i ≠ 0) :
    price a u (other i) = rest u i ∧
    price a u (alternating i) = rest u i ∧
    price a u (difference i) = high a u+solo u i := by
  have hix := (by decide : ∀ l : I, l ≠ 0 → l = 1 ∨ l = 2 ∨ l = 3) i hi
  rcases hix with rfl|rfl|rfl <;>
    norm_num [price,Fin.sum_univ_four,wt,other,alternating,difference,rest] <;> ring_nf

lemma paired_attain (a : ℝ) (u v : Vec) (i : I) (hi : i ≠ 0) : attain a u v (paired a u v i) := by
  refine ⟨_,_,pair_frame i hi,?_⟩
  rw [Fin.sum_univ_four]
  change root (price a u (point 0)*price a v (H 0))+
    root (price a u (point i)*price a v (H i))+
    root (price a u (other i)*price a v (difference i))+
    root (price a u (alternating i)*price a v (alternating i)) = _
  rw [point_price,point_price,full_price,full_price,(other_price a u i hi).1,
    (other_price a v i hi).2.2,(other_price a u i hi).2.1,(other_price a v i hi).2.1]
  simp [wt,hi,paired]

lemma pivot_attain (a : ℝ) (u v : Vec) : attain a u v (pivot a u v) := by
  have h (i : I) (hi : i ≠ 0) :
      price a u (point i)*price a v ((-2:ℝ) • other i) = 2*solo u i*rest v i := by
    have he : price a v ((-2:ℝ) • other i) = 2*price a v (other i) := by
      unfold price
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    rw [he,(other_price a v i hi).1,point_price,wt,ite_eq_right hi]
    ring
  refine ⟨_,_,pivot_frame,?_⟩
  rw [Fin.sum_univ_four]
  change root (price a u (H 0)*price a v (H 0))+
    root (price a u (point 1)*price a v ((-2:ℝ) • other 1))+
    root (price a u (point 2)*price a v ((-2:ℝ) • other 2))+
    root (price a u (point 3)*price a v ((-2:ℝ) • other 3)) = _
  rw [full_price,full_price,h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  rfl

lemma swap_attain (h : attain a u v z) : attain a v u z := by
  obtain ⟨x,y,hf,he⟩ := h
  exact ⟨y,x,frame_swap hf,(sum_congr rfl (fun _ _ => congrArg root (mul_comm ..))).trans he⟩

def weightedMatrix (a : ℝ) (u v : Vec) : Mat :=
  Matrix.of (fun i j => wt a u i * H i j * wt a v j)

def realized (a : ℝ) (u v : Vec) (z : ℝ) :=
  ∃ x y : I → Vec, (∑ k, vecMulVec (x k) (y k)) = weightedMatrix a u v ∧
    (∑ k, root (mass (vecMulVec (x k) (y k)))) = z

lemma realize (h : attain a u v z) : realized a u v z := by
  obtain ⟨x,y,hf,he⟩ := h
  let scale (w s : Vec) (i : I) := wt a w i*s i
  have hprice (w s : Vec) : lengthV (scale w s) = price a w s := by
    refine sum_congr rfl fun i _ => ?_
    have hn : 0 ≤ wt a w i := by unfold wt high solo; split <;> positivity
    exact (abs_mul _ _).trans (congrArg (· * |s i|) (abs_of_nonneg hn))
  refine ⟨fun k => scale u (x k),fun k => scale v (y k),?_,?_⟩
  · ext i j
    rw [Matrix.sum_apply,weightedMatrix,of_apply,← hf,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    simp only [vecMulVec_apply,scale]
    ring
  simpa only [mass_rank,hprice] using he

/-- Both orientations of the row split and the pivot give exact upper
prices. Their minimum decreases strictly under every normalized nonzero
independent perturbation in the stated neighborhood. -/
theorem local_maximum (ha : window a) (meet : splitCost a = pivotCost a)
    (hu : Motion t u) (hv : Motion t v)
    (hit : ∃ i, t ≤ |u i| ∨ t ≤ |v i|) :
    ∃ z, z < splitCost a ∧ realized a u v z := by
  rcases strict_drop ha meet hu hv hit with h|⟨i,hi,h⟩|⟨i,hi,h⟩
  · exact ⟨_,h,realize (pivot_attain ..)⟩
  · exact ⟨_,h,realize (paired_attain _ _ _ i hi)⟩
  · exact ⟨_,h,realize (swap_attain (paired_attain _ _ _ i hi))⟩

end CondensedApex.Rigidity
