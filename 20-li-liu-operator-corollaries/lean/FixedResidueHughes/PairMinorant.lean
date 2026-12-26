import FixedResidueHughes.SquareIntervals
import FixedResidueHughes.SieveBoxes

namespace FixedResidueHughes

def buchstabPairs (f : ℚ → ℚ → ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: t => (t.map (f a)).sum + buchstabPairs f t

theorem pairRow (a : ℚ) (t : List ℚ) :
    (t.map fun b => a+b).sum = (t.length:ℚ)*a + t.sum := by
  induction t with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons, Nat.cast_add,Nat.cast_one,ih]
    ring

theorem pairIdentity (s : List ℚ) :
    buchstabPairs (fun a b => a+b) s = ((s.length:ℚ)-1)*s.sum := by
  induction s with
  | nil => simp [buchstabPairs]
  | cons a l ih =>
    rw [buchstabPairs,pairRow,ih,List.length_cons,List.sum_cons]
    push_cast
    ring

theorem pairSubset (s : List ℚ) (f : ℚ → ℚ → ℚ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a b ≤ a+b) :
    buchstabPairs f s ≤ buchstabPairs (fun a b => a+b) s := by
  induction s with
  | nil => simp [buchstabPairs]
  | cons a l ih =>
    rw [buchstabPairs,buchstabPairs]
    refine add_le_add ?_ (ih fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hr : ∀ t : List ℚ, (∀ b ∈ t, f a b ≤ a+b) →
        (t.map (f a)).sum ≤ (t.map fun b => a+b).sum := by
      intro t
      induction t with
      | nil => simp
      | cons b t hi =>
        intro h
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (h b (by simp)) (hi fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact hr l (fun b hb => hf a (by simp) b (List.mem_cons_of_mem _ hb))

theorem lowMinorant (s : List ℚ) (L : ℚ) (hn : s ≠ [])
    (h : s.sum ≤ 1) (hp : ∀ a ∈ s, 0 ≤ a) :
    buchstabPairs (fun a b => if a+b < L then a+b else 0) s ≤ (s.length:ℚ)-1 := by
  have hl : (1:ℚ) ≤ s.length := by
    exact_mod_cast List.length_pos_iff.mpr hn
  refine le_trans (pairSubset _ _ ?_) ?_
  · intro a ha b hb
    split
    · exact le_rfl
    · exact add_nonneg (hp _ ha) (hp _ hb)
  rw [pairIdentity]
  exact mul_le_of_le_one_right (by linarith) h

def bandLeft : ℚ := 4604/10000
def bandRight : ℚ := 1-bandLeft
def bandWidth : ℚ := bandRight-bandLeft
def lastShort : ℚ := 14965/100000

theorem bandConstants :
    1/100 < liftDelta ∧ 31/3156 < liftDelta ∧ 1/200 < liftDelta/2 ∧
    1/2-bandLeft < 3961/100000 ∧ 1/2+liftDelta+3*bandWidth < 1 ∧
    bandLeft/4 < lastShort ∧ bandWidth < lastShort ∧
    bandRight-lastShort > 2*bandWidth ∧ bandRight-lastShort > lastShort ∧
    bandLeft < 4*lastShort ∧ 7*lastShort > 1 ∧ 5*bandWidth < bandLeft ∧
    lastShort + 5*(1/2+liftDelta)/3 < 1 := by
  norm_num [liftDelta, bandLeft, bandRight, lastShort, bandWidth]

theorem shiftedBox (m n a : ℚ) (hm : m ≤ bandLeft) (hn : n ≤ lastShort)
    (ha : 17005/100000 ≤ a) (hu : a ≤ 17006/100000)
    (hf : -1/100000 ≤ m+2*n+5*(1/2+liftDelta)/2-2) :
    let q := 1/2+liftDelta
    let t := q-1+m+n
    let s := 2*t+q/2-m+2/100000
    0 < s ∧ s < t ∧ t < n ∧ 2*t < q ∧ 2*(q-m) < a ∧ t < a ∧
    q-a-t > n ∧ 2*s < 2*t-a ∧ 2*s < 2*t-(q-a)/2 := by
  unfold bandLeft at hm
  unfold lastShort at hn
  unfold liftDelta at *
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- A second unweighted difference requires even the last two
completion bounds to beat four times the requested saving. -/
theorem moreBoxSteps (q m n s c : ℚ)
    (h : 2*(q-1+m+n)+q/2-m < s)
    (ha : 4*s < c/2) (hb : 4*s < 2*(q-1+m+n)-c/2) :
    9*q+3*m+7*n < 7 := by linarith

theorem criticalBox (q m n : ℚ) (hq : 51/100 ≤ q) (hm : 46/100 ≤ m)
    (hn : 15/100 ≤ n) : 7 < 9*q+3*m+7*n := by linarith

theorem fifthGap (a b c d e : ℚ)
    (ha : a=1/5) (hb : b=a) (hc : c=a) (hd : d=a) (he : e=a) :
    a+b < bandLeft ∧ bandRight < c+d+e ∧ 1/10 < a+b := by
  unfold bandRight bandLeft
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem orderedFourth (a b c d : ℚ)
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (h : a+b+c+d=1) :
    a+b ≤ a+c ∧ a+c ≤ 1/2 ∧ b+c ≤ b+d ∧
    (a+d < bandLeft ↔ bandRight < b+c) ∧ (b+c < bandLeft ↔ bandRight < a+d) := by
  unfold bandRight
  refine ⟨?_,?_,?_,⟨fun _ => ?_,fun _ => ?_⟩,⟨fun _ => ?_,fun _ => ?_⟩⟩ <;> linarith

theorem fourthCharges (a b c d : ℚ) (h : a+b+c+d=1) :
    3-((a+b)+(a+c)+(b+c))=1+2*d ∧ 3-((a+b)+(a+c)+(a+d))=2-2*a := by
  constructor <;> linarith

theorem fifthVolume (a b c d e : ℚ) (ha : lastShort ≤ a) (hb : a ≤ b)
    (hc : b ≤ c) (he : d ≤ e) (h : a+b+c+d+e=1) :
    4*(d-lastShort) ≤ 1 ∧ (bandRight < d+e → a+b+c < bandLeft) := by
  unfold lastShort at *
  unfold bandRight bandLeft
  refine ⟨?_,fun _ => ?_⟩ <;> linarith

end FixedResidueHughes
