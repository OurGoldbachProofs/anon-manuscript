import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

theorem suppressed_excess (branch : List Nat) (twos : Nat)
    (minDeg : ∀ d ∈ branch, 3 ≤ d)
    (handshake : branch.sum + 2 * twos = 2 * (branch.length + twos + 1)) :
    branch = [4] ∨ branch = [3,3] := by
  have bound : ∀ L : List Nat, (∀ d ∈ L, 3 ≤ d) → 3 * L.length ≤ L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := h a (by simp)
      specialize ih (fun d hd => h d (List.mem_cons_of_mem a hd))
      simp only [List.length_cons, List.sum_cons]
      omega
  have short : branch.length ≤ 2 := by
    have := bound branch minDeg
    omega
  rcases branch with _ | ⟨x, _ | ⟨y, _ | ⟨z, L⟩⟩⟩
  · simp at handshake
    omega
  · simp at handshake ⊢
    omega
  · have hx := minDeg x (by simp)
    have hy := minDeg y (by simp)
    simp at handshake ⊢
    omega
  · simp at short

theorem two_poles (l r c : Nat) (left : 2*l+c = 3) (right : 2*r+c = 3) :
    (l = 0 ∧ r = 0 ∧ c = 3) ∨ (l = 1 ∧ r = 1 ∧ c = 1) := by omega

theorem keep_two_edges {m n : Nat} (excess : n < m) (hn : 1 ≤ n) :
    2 ≤ m - (n-1) ∧ n - 1 + 2 = n + 1 := by omega

theorem odd_double_excess {m n : Nat} (h : n < m) (len : Nat) :
    n + len < m + len := by omega

theorem theta_halves {a b c : Nat} (one : 1 ≤ a) (two : 2 ≤ b) (three : 2 ≤ c)
    (ab : (a+b)%2 = 0) (ac : (a+c)%2 = 0) :
    ∃ u v, 2 ≤ u ∧ 2 ≤ v ∧ a+b = 2*u ∧ a+c = 2*v := by
  refine ⟨(a+b)/2,(a+c)/2,?_⟩
  omega

theorem bell_halves {p q l : Nat} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (ep : p%2 = 0) (eq : q%2 = 0) :
    ∃ u v, 2 ≤ u ∧ 2 ≤ v ∧ p + 2*l = 2*u ∧ q = 2*v := by
  refine ⟨p/2+l,q/2,?_⟩
  omega

inductive Shape where
  | wedge (p q : Nat)
  | bridge (p q l : Nat)
  | theta (a b c : Nat)

def BipartiteCore : Shape → Prop
  | .wedge p q => 3 ≤ p ∧ 3 ≤ q ∧ p%2 = 0 ∧ q%2 = 0
  | .bridge p q l => 3 ≤ p ∧ 3 ≤ q ∧ 1 ≤ l ∧ p%2 = 0 ∧ q%2 = 0
  | .theta a b c => 1 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ (a+b)%2 = 0 ∧ (a+c)%2 = 0

structure Doubling (D : Shape → Prop) : Prop where
  path : ∀ a b c, BipartiteCore (.theta a b c) →
    D (.theta a b c) → D (.wedge (a+b) (a+c))
  stem : ∀ p q l, BipartiteCore (.bridge p q l) →
    D (.bridge p q l) → D (.wedge (p+2*l) q)

theorem compressed_reduction {D : Shape → Prop} (H : Doubling D) :
    (∀ s, BipartiteCore s → ¬ D s) ↔
    (∀ a b, 2 ≤ a → 2 ≤ b → ¬ D (.wedge (2*a) (2*b))) := by
  constructor
  · intro h a b ha hb
    apply h
    unfold BipartiteCore
    omega
  intro h s core draw
  cases s with
  | wedge p q =>
    obtain ⟨hp,hq,ep,eq⟩ := core
    obtain ⟨a,b,ha,hb,x,y⟩ := bell_halves (l := 0) hp hq ep eq
    apply h a b ha hb
    rw [← x, ← y]
    exact draw
  | bridge p q l =>
    have g := H.stem p q l core draw
    obtain ⟨hp,hq,_,ep,eq⟩ := core
    obtain ⟨a,b,ha,hb,x,y⟩ := bell_halves (l := l) hp hq ep eq
    apply h a b ha hb
    rw [← x, ← y]
    exact g
  | theta a b c =>
    have g := H.path a b c core draw
    obtain ⟨ha,hb,hc,ab,ac⟩ := core
    obtain ⟨u,v,hu,hv,x,y⟩ := theta_halves ha hb hc ab ac
    apply h u v hu hv
    rw [← x, ← y]
    exact g

theorem excursion {p b v : Nat} (small : 17 ≤ v) (vertices : v+1 ≤ p+b) :
    18 ≤ p+b := by omega

theorem unique_exit {p q r k : Nat} (pmax : p ≤ 12)
    (cap : p+q ≤ 24) (fee : k*(18-p)+r ≤ q)
    (edge : 0 < r ∨ p < 12) (leaves : 1 ≤ k) : k = 1 := by
  by_contra h
  have b := Nat.mul_le_mul_right (18-p) (show 2 ≤ k by omega)
  omega

theorem shared_limit {p q r : Nat} (pmin : 8 ≤ p) (pm : p ≤ q)
    (cap : p+q ≤ 24) (ex : 18+r ≤ p+q) :
    r ≤ 6 ∧ 2 ≤ p-r ∧ 2 ≤ q-r := by omega

theorem two_exits {a b c : Nat} (a0 : 1 ≤ a) (b0 : 6 ≤ b) (c0 : 6 ≤ c)
    (tot : b+c ≤ 12) (inside : a ≤ 6) (size : 18 ≤ a+b+c) :
    a = 6 ∧ b = 6 ∧ c = 6 := by omega

theorem gap_distance {p q l : Nat} (cutoff : 26 ≤ p+2*l+q) :
    26 ≤ 2*l+p+q := by omega

theorem whole_hexagon {p j : Nat} (short : p + 2*j ≤ 14)
    (cutoff : 24 ≤ 6 + 2*j + p) : False := by omega

theorem parallel_counts {a k : Nat} (a3 : 3 ≤ a) (a6 : a ≤ 6)
    (k3 : 3 ≤ k) :
    let w := 6 - a
    let m := k * (2*a + 2*w)
    let n := 2 + k * (2*a + 2*w - 2)
    36 ≤ m ∧ m = 12*k ∧ n = 2+10*k ∧ n + 2*k = m + 2 ∧ 5*m+12 = 6*n := by
  have h : 2*a + 2*(6-a) = 12 := by omega
  dsimp
  rw [h]
  simp only [Nat.mul_comm k, true_and, show (12 : Nat) - 2 = 10 by decide]
  omega

theorem doubled_targets {a : Nat} (lo : 3 ≤ a) (hi : a ≤ 5) :
    let w := 6-a
    let p := 2*a
    let q := 24-p
    let long := 24-3*a
    p+q = 24 ∧ p+4*w = q ∧ 2*a+long ≥ 18 ∧
    2*p+2*w ≥ 18 ∧ a+long = q ∧ 2*q > 24 := by
  dsimp
  omega

theorem extremal_bell :
    let m := 6+6+7
    let n := m-1
    let f := 3
    6*m = 38*f ∧ 16*m = 19*(n-2) ∧ 6+6+2*7 = 26 := by decide

end ConwayThrackleFigureEightSystems
