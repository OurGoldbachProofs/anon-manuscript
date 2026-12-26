import ExactOddAsymptotic.Threshold.OverHalfRegions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf
noncomputable section

def comparePart (x y : ℝ) : ℝ := if x < y then 1 else if x = y then 1/2 else 0
def half (x : ℝ) : ℝ := comparePart x (1-x)
def pick (x : ℝ) : ℝ := if floorX ≤ x ∧ x ≤ capX then 1 else 0
def visit (x y : ℝ) : ℝ := pick x * comparePart y (1-x-y)
def both (x y : ℝ) : ℝ := visit x y + visit y x

def pairs (f : ℝ → ℝ → ℝ) : List ℝ → ℝ :=
  List.rec (motive := fun _ => ℝ) 0 (fun x xs acc => (xs.map (f x)).sum + acc)

def N (xs : List ℝ) : ℝ := (xs.map half).sum + pairs (fun x y => half (x+y)) xs
def B (xs : List ℝ) : ℝ := pairs both xs
def restricted (x y : ℝ) : ℝ :=
  if floorX ≤ x ∧ floorX ≤ y then both x y else 0
def B₀ (xs : List ℝ) : ℝ := pairs restricted xs
def U (xs : List ℝ) : ℝ := (xs.map pick).sum
def mu (xs : List ℝ) : ℝ := (-1:ℝ)^xs.length
def Z (xs : List ℝ) : ℝ := -mu xs * U xs
def prime (xs : List ℝ) : ℝ := if xs.length = 1 then 1 else 0

theorem visit_support {x y : ℝ} (hy : floorX ≤ y) (h : visit x y ≠ 0) :
    2*floorX ≤ x+y ∧ x+y ≤ 1-room := by
  unfold visit pick comparePart at h
  split at h
  · rename_i a
    obtain ⟨l,r⟩ := a
    unfold capX room at *
    split at h
    · constructor <;> linarith
    split at h
    · constructor <;> linarith
    simp at h
  simp at h

theorem restricted_support {x y : ℝ} (h : restricted x y ≠ 0) :
    2*floorX ≤ x+y ∧ x+y ≤ 1-room := by
  unfold restricted at h
  split at h
  · rename_i hh
    by_cases e : visit x y = 0
    · unfold both at h
      rw [e, zero_add] at h
      rw [add_comm x y]
      exact visit_support hh.1 h
    exact visit_support hh.2 e
  contradiction

theorem restricted_agrees (xs : List ℝ) (hl : ∀ x ∈ xs, floorX ≤ x) : B xs = B₀ xs := by
  unfold B B₀
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hl
    change (xs.map (both x)).sum + pairs both xs =
      (xs.map (restricted x)).sum + pairs restricted xs
    rw [ih hl.2]
    have e : xs.map (both x) = xs.map (restricted x) := by
      apply List.map_congr_left
      intro y hy
      exact (ite_eq_left (show floorX ≤ x ∧ floorX ≤ y from ⟨hl.1,hl.2 y hy⟩)).symm
    rw [e]

theorem comparison (x y : ℝ) : comparePart x y + comparePart y x = 1 := by
  unfold comparePart
  split_ifs <;> linarith! +splitNe

theorem half_pair {x y : ℝ} (h : x+y=1) : half x + half y = 1 := by
  unfold half
  rw [show 1-x=y by linarith, show 1-y=x by linarith]
  exact comparison _ _

theorem half_one {x : ℝ} (h : x < 1/2) : half x = 1 :=
  ite_eq_left (show x < 1-x by linarith)

theorem half_zero {x : ℝ} (h : 1/2 < x) : half x = 0 := by
  unfold half comparePart
  split_ifs <;> linarith

theorem two_visits {x y z : ℝ} (h : x+y+z = 1) :
    visit x y + visit x z = pick x := by
  unfold visit
  rw [show 1-x-y = z by linarith, show 1-x-z = y by linarith, ← mul_add, comparison, mul_one]

theorem four_visit {x y : ℝ} (hl : floorX ≤ x) (hx : x ≤ capX) (hy : y ≤ capX) :
    visit x y = 1 := by
  have e : y < 1-x-y := by unfold capX at *; linarith
  unfold visit pick comparePart
  rw [ite_eq_left ⟨hl,hx⟩, ite_eq_left e, mul_one]

theorem four_pair {x y : ℝ} (hx : floorX ≤ x ∧ x ≤ capX) (hy : floorX ≤ y ∧ y ≤ capX) :
    both x y = 2 := by
  unfold both
  rw [four_visit hx.1 hx.2 hy.2, four_visit hy.1 hy.2 hx.2]
  norm_num

theorem sum_four {a b c d : ℝ} (ha : floorX ≤ a) (hb : floorX ≤ b) (hc : floorX ≤ c)
    (hd : floorX ≤ d) (hs : a+b+c+d=1) : N [a,b,c,d] = 7 ∧ B [a,b,c,d] = 12 := by
  have ea : floorX ≤ a ∧ a ≤ capX := ⟨ha, by unfold floorX capX at *; linarith⟩
  have eb : floorX ≤ b ∧ b ≤ capX := ⟨hb, by unfold floorX capX at *; linarith⟩
  have ec : floorX ≤ c ∧ c ≤ capX := ⟨hc, by unfold floorX capX at *; linarith⟩
  have ed : floorX ≤ d ∧ d ≤ capX := ⟨hd, by unfold floorX capX at *; linarith⟩
  have e : capX < 1/2 := by unfold capX; norm_num
  simp only [N, B, pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    half_one (ea.2.trans_lt e), half_one (eb.2.trans_lt e),
    half_one (ec.2.trans_lt e), half_one (ed.2.trans_lt e),
    four_pair ea eb, four_pair ea ec, four_pair ea ed, four_pair eb ec,
    four_pair eb ed, four_pair ec ed]
  constructor
  · linarith only [half_pair (show a+b+(c+d)=1 by linarith),
      half_pair (show a+c+(b+d)=1 by linarith), half_pair (show a+d+(b+c)=1 by linarith)]
  norm_num

theorem sum_three {a b c : ℝ} (h : a+b+c = 1) :
    N [a,b,c] = 3 ∧ B [a,b,c] = U [a,b,c] := by
  simp only [N, U, B, pairs, both, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  constructor
  · linarith only [half_pair h, half_pair (show a+c+b=1 by linarith),
      half_pair (show b+c+a=1 by linarith)]
  linarith only [two_visits h, two_visits (show b+a+c=1 by linarith),
    two_visits (show c+a+b=1 by linarith)]

def residual (xs : List ℝ) : ℝ :=
  12 * prime xs - (8 - 4*mu xs - 4*N xs + 2*B xs - U xs - Z xs)

theorem identity (xs : List ℝ) (hs : xs.sum = 1) (hl : ∀ x ∈ xs, floorX ≤ x) :
    residual xs = 0 := by
  match xs with
  | [] => simp at hs
  | [a] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    subst a
    have h : pick 1 = 0 := by unfold pick capX; norm_num
    norm_num [residual, prime, mu, N, B, U, Z, pairs, h, half_zero (show (1:ℝ)/2 < 1 by norm_num)]
  | [a,b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    simp only [List.forall_mem_cons] at hl
    have h₁ : 0 < a := by have := hl.1; unfold floorX at *; linarith
    have h₂ : 0 < b := by have := hl.2.1; unfold floorX at *; linarith
    have no {x y : ℝ} (e : x+y=1) (hy : 0 < y) : visit x y = 0 := by
      unfold visit comparePart
      rw [ite_eq_right (by linarith : ¬ y < 1-x-y), ite_eq_right (by linarith : ¬ y = 1-x-y), mul_zero]
    have nh := half_pair hs
    norm_num [residual, prime, Z, mu, N, B, pairs, both, no hs h₂,
      no (show b+a=1 by linarith) h₁, hs, half_zero (show (1:ℝ)/2 < 1 by norm_num)]
    linarith
  | [a,b,c] =>
    simp only [List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at hs
    obtain ⟨nh,bh⟩ := sum_three hs
    norm_num [residual, prime, Z, mu, nh, bh]
    ring
  | [a,b,c,d] =>
    simp only [List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at hs
    simp only [List.forall_mem_cons] at hl
    obtain ⟨nh,bh⟩ := sum_four hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hs
    norm_num [residual, prime, Z, mu, nh, bh]
  | a::b::c::d::e::tl =>
    simp only [List.sum_cons] at hs
    simp only [List.forall_mem_cons] at hl
    have htl : 0 ≤ tl.sum := List.sum_nonneg fun x hx =>
      le_trans (by unfold floorX; norm_num : (0:ℝ) ≤ floorX) (hl.2.2.2.2.2 x hx)
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := hl
    unfold floorX at *
    linarith

end
end ExactOddAsymptotic.Threshold.OverHalf
