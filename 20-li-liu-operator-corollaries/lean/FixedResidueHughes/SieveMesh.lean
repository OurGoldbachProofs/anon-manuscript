import FixedResidueHughes.LiftWindows

namespace FixedResidueHughes

def sieveLeft : ℚ := 4611/10000
def sieveSmall : ℚ := 1491/10000

theorem meshWindows :
    1/98 < stepDelta ∧ 1/200 < stepDelta/2 ∧
    1/2-sieveLeft < 3892/100000 ∧ 1/2+stepDelta+3*(1-2*sieveLeft)<1 ∧
    7*sieveSmall > 1 ∧ sieveLeft/4 < sieveSmall ∧
    1-2*sieveLeft < sieveSmall ∧ 1-sieveLeft-sieveSmall > 2*(1-2*sieveLeft) ∧
    1-sieveLeft-sieveSmall > sieveSmall ∧
    1-sieveSmall-5*(1/2+stepDelta)/3 = 1/15000 := by
  norm_num [stepDelta,sieveLeft,sieveSmall]

theorem meshSmooth (m n a : ℚ) (hm : m ≤ sieveLeft) (hn : n ≤ sieveSmall)
    (ha : 17016/100000 ≤ a) (ha' : a ≤ 17017/100000)
    (hf : -1/100000 ≤ m+2*n+5*(1/2+stepDelta)/2-2) :
    let q := 1/2+stepDelta
    let t := q-1+m+n
    let s := 2*t+q/2-m+2/100000
    0 < s ∧ s < t ∧ t < n ∧ 2*t < q ∧ 2*(q-m) < a ∧ t < a ∧
    q-a-t > n ∧ 2*s < 2*t-a ∧ 2*s < 2*t-(q-a)/2 := by
  unfold sieveLeft at hm
  unfold sieveSmall at hn
  unfold stepDelta at *
  dsimp only
  (repeat' apply And.intro) <;> linarith

/-- The complement of a pair decides which member can contribute.
The three complementary pairs give three unit caps. -/
theorem complementaryCap (a b v w : ℚ) (h : a+b ≥ 1)
    (hv : v ≤ 1) (hw : w ≤ 1)
    (ha : sieveLeft ≤ a → v=0) (hb : sieveLeft ≤ b → w=0) : v+w ≤ 1 := by
  by_cases hi : sieveLeft ≤ a
  · rw [ha hi]
    linarith
  have hj : sieveLeft ≤ b := by unfold sieveLeft at *; linarith
  rw [hb hj]
  linarith

theorem threeLowPairs (a b c : ℚ) (hc : c < sieveLeft) (h : a+b+c ≥ 1) :
    1-sieveLeft < a+b := by linarith

/-- In a covered box, keep the signed discrepancy, even for a negative
residual coefficient. Only uncovered boxes require a lower bound. -/
theorem centreSigned (K W x y : ℚ) :
    W*x+(K-W)*y+(K-W)*(x-y)=K*x := by ring

theorem outsideSigned (K W x : ℚ) (h : W ≤ K) (hx : 0 ≤ x) :
    W*x ≤ K*x := mul_le_mul_of_nonneg_right h hx

theorem pairEnvelope (s : List ℚ) (f u : ℚ → ℚ → ℚ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a b ≤ u a b) :
    buchstabPairs f s ≤ buchstabPairs u s := by
  induction s with
  | nil => simp [buchstabPairs]
  | cons a t ih =>
    rw [buchstabPairs,buchstabPairs]
    apply add_le_add _ (ih fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hr : ∀ v : List ℚ, (∀ b ∈ v, f a b ≤ u a b) →
        (v.map (f a)).sum ≤ (v.map (u a)).sum := by
      intro v h
      induction v with
      | nil => simp
      | cons b l hi =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (h b (by simp)) (hi fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact hr t (fun x hx => hf a (by simp) x (List.mem_cons_of_mem _ hx))

theorem lowOnlyLimit (a b c : ℚ) (ha : a < sieveLeft) (hb : b < sieveLeft)
    (hc : c < sieveLeft) (h : a+b+c=1) (f : ℚ → ℚ → ℚ)
    (hf : ∀ x y, sieveLeft ≤ x+y → f x y=0) :
    buchstabPairs f [a,b,c] = 0 := by
  unfold sieveLeft at *
  simp [buchstabPairs,hf a b (by linarith),hf a c (by linarith),hf b c (by linarith)]

end FixedResidueHughes
