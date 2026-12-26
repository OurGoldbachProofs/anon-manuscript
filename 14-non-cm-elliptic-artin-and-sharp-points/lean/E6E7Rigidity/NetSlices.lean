import SlotArithmetic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace NetSlices
open NetHalves SlotArithmetic

def idx (k s g b i : ℕ) := s*k*g + s*i + b
def stripe (u n k s : ℕ) := digits (u*s*k) n * (2^(u*s)-1)
def plane (u n k s i : ℕ) := stripe u n k s <<< (u*s*i)

theorem down (u n k s i : ℕ) :
    plane u n k s (i+1) >>> (u*s) = plane u n k s i := by
  rw [plane,plane,Nat.mul_succ,Nat.shiftLeft_add,Nat.shiftLeft_shiftRight]

theorem addr (k s n g b i : ℕ) (hg : g < n) (hb : b < s) (hi : i < k) :
    idx k s g b i < s*k*n := calc
  _ < s*k*g + s*(i+1) := by unfold idx; rw [Nat.mul_succ]; omega
  _ ≤ s*k*g+s*k := Nat.add_le_add_left (Nat.mul_le_mul_left s hi) _
  _ ≤ _ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hg

theorem filter (u n k s g b i j : ℕ) (hu : 0 < u) (hg : g < n)
    (hb : b < s) (hi : i < k) (hj : j < k) :
    slot u (plane u n k s j) (idx k s g b i) = if i = j then 2^u-1 else 0 := by
  have hw : 0 < u*s := Nat.mul_pos hu (by omega)
  have hk : 0 < u*s*k := Nat.mul_pos hw (by omega)
  have he : plane u n k s j = digits (u*s*k) n * ((2^(u*s)-1) <<< (u*s*j)) := by
    simp only [plane,stripe,Nat.shiftLeft_eq,mul_assoc]
  have hl : (2^(u*s)-1) <<< (u*s*j) < 2^(u*s*k) := by
    rw [Nat.shiftLeft_eq]
    calc
      _ < 2^(u*s)*2^(u*s*j) := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
      _ ≤ _ := by
        rw [← pow_add,add_comm,← Nat.mul_succ]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj)
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases h : l < u
  · have hlo : u*s*i ≤ u*(s*i+b)+l := by rw [Nat.mul_add,Nat.mul_assoc]; omega
    have hhi : u*(s*i+b)+l < u*s*(i+1) := calc
      _ < u*(s*i+b+1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := by
        rw [Nat.mul_assoc u s (i+1),Nat.mul_succ s i]
        exact Nat.mul_le_mul_left _ (by omega)
    have hd := hhi.trans_le (Nat.mul_le_mul_left (u*s) hi)
    rw [bit _ _ _ _ h,show u*idx k s g b i+l = u*s*k*g+(u*(s*i+b)+l) by unfold idx; ring,
      ← bit _ _ _ _ hd,he,digit _ _ _ _ hk hl,ite_eq_left hg,
      Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
    rcases lt_trichotomy i j with a|a|a
    · have : u*s*(i+1) ≤ u*s*j := Nat.mul_le_mul_left (u*s) a
      rw [ite_eq_right a.ne,decide_eq_false (by exact not_le.mpr (hhi.trans_le this)),Bool.false_and]; simp
    · subst j
      simp [Nat.mul_succ] at hhi
      simp [hlo,show u*(s*i+b)+l-u*s*i < u*s by omega,h]
    · have hh := Nat.mul_le_mul_left (u*s) a
      rw [Nat.mul_succ] at hh
      rw [ite_eq_right a.ne',decide_eq_false (show ¬ u*(s*i+b)+l-u*s*j < u*s by omega),
        Bool.and_false]; simp
  rw [slot,Nat.testBit_mod_two_pow,decide_eq_false h,Bool.false_and]
  split <;> simp [Nat.testBit_two_pow_sub_one,h]

theorem select (u n k s g b i j p : ℕ) (hu : 0 < u) (hg : g < n)
    (hb : b < s) (hi : i < k) (hj : j < k) :
    slot u (p &&& plane u n k s j) (idx k s g b i) =
      if i = j then slot u p (idx k s g b i) else 0 := by
  rw [maskAnd,filter _ _ _ _ _ _ _ _ hu hg hb hi hj]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,slot,Nat.mod_mod]
  · simp

theorem clear (u n s lo hi d p : ℕ) (hu : 0 < u) (hp : clean u p) :
    let q := gather (u*s) (keep u n) lo hi d p
    clean u q.1 ∧ clean u q.2 := by
  induction d generalizing hi p with
  | zero => exact ⟨cleanAnd _ _ _ hp,cleanAnd _ _ _ hp⟩
  | succ d ih =>
    have h := ih (hi >>> (u*s)) _ (cleanStep u n p (u*s) hu)
    exact ⟨cleanOr _ _ _ (cleanAnd _ _ _ hp) (cleanShift _ _ _ h.1),
      cleanOr _ _ _ (cleanAnd _ _ _ hp) h.2⟩

def mix : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, f, i => f i
  | j+1, f, i => mix j (fun z => (f z+f (z+1))/2) i

def line (u k s g b p : ℕ) := fun i => slot u p (idx k s g b i)

theorem same (j : ℕ) (f h : ℕ → ℕ) (i : ℕ) (e : ∀ z ≤ j, f (i+z) = h (i+z)) :
    mix j f i = mix j h i := by
  induction j generalizing f h with
  | zero => exact e 0 le_rfl
  | succ j ih =>
    rw [mix,mix]
    apply ih
    intro z hz
    rw [e z (by omega),Nat.add_assoc,e (z+1) (by omega)]

theorem sides (u n k s g b i d a p : ℕ) (hu : 0 < u) (hg : g < n)
    (hb : b < s) (hi : i < k) (hd : a+d < k) (hp : clean u p) :
    let w := u*s
    let q := gather w (keep u (s*k*n)) (stripe u n k s) (plane u n k s d) d p
    let f := line u k s g b p
    line u k s g b (q.1 <<< (w*a)) i = (if a ≤ i ∧ i ≤ a+d then mix (i-a) f 0 else 0) ∧
      line u k s g b q.2 i = (if i ≤ d then mix (d-i) f i else 0) := by
  have hs : ∀ a, stripe u n k s <<< (u*s*a) = plane u n k s a := fun _ => rfl
  induction d generalizing a p with
  | zero =>
    simp only [gather,Nat.shiftLeft_and_distrib,hs,line]
    rw [select _ _ _ _ _ _ _ _ _ hu hg hb hi (by omega),select _ _ _ _ _ _ _ _ _ hu hg hb hi (by omega)]
    constructor
    · by_cases h : i = a
      · subst i
        simp only [le_refl,Nat.add_zero,and_self,↓reduceIte,Nat.sub_self,mix]
        rw [show idx k s g b a = idx k s g b 0 + s*a by unfold idx; ring,
            Nat.mul_assoc u s,shift]
        rfl
      rw [ite_eq_right h,ite_eq_right (show ¬(a ≤ i ∧ i ≤ a+0) by omega)]
    · by_cases h : i = 0 <;> simp [h,mix,line]
  | succ d ih =>
    let q := step (u*s) (keep u (s*k*n)) p
    obtain ⟨hl,hr⟩ := ih (a+1) q (by omega) (cleanStep _ _ _ _ hu)
    have he (x y : ℕ) (hy : x+y ≤ d) :
        mix y (line u k s g b q) x = mix (y+1) (line u k s g b p) x := by
      rw [mix]
      apply same
      intro z hz
      unfold line q
      rw [show idx k s g b (x+z+1) = idx k s g b (x+z) + s by unfold idx; ring,
        average _ _ _ _ _ hu hp (addr _ _ _ _ _ _ hg hb (by omega))]
    dsimp only [line] at hl hr
    dsimp only [line,gather]
    rw [down,Nat.shiftLeft_or_distrib,Nat.shiftLeft_and_distrib,hs,← Nat.shiftLeft_add,
      show u*s+u*s*a = u*s*(a+1) by ring,maskOr,maskOr,
      select _ _ _ _ _ _ _ _ _ hu hg hb hi (by omega),select _ _ _ _ _ _ _ _ _ hu hg hb hi (by omega),
      hl,hr]
    constructor
    · rcases lt_trichotomy i a with h|h|h
      · simp [h.ne,show ¬ a+1 ≤ i by omega,show ¬ a ≤ i by omega]
      · subst i
        simp only [↓reduceIte,show ¬ a+1 ≤ a by omega,false_and,Nat.or_zero,le_refl,
          Nat.le_add_right,and_self,Nat.sub_self,mix]
        rw [show idx k s g b a = idx k s g b 0 + s*a by unfold idx; ring,
          Nat.mul_assoc u s,shift]
        rfl
      · by_cases hh : i ≤ a+1+d
        · rw [ite_eq_right h.ne',ite_eq_left (show a+1 ≤ i ∧ i ≤ a+1+d by omega),Nat.zero_or,
            ite_eq_left (show a ≤ i ∧ i ≤ a+d.succ by omega)]
          rw [show i-a=i-(a+1)+1 by omega]
          exact he _ _ (by omega)
        · simp [h.ne',hh,show ¬i ≤ a+d.succ by omega]
    · rcases lt_trichotomy i (d+1) with h|h|h
      · rw [ite_eq_right h.ne,ite_eq_left (show i ≤ d by omega),Nat.zero_or,ite_eq_left h.le,
          show d+1-i=d-i+1 by omega]
        exact he _ _ (by omega)
      · subst i
        simp [mix,line]
      · simp [h.ne',show ¬ d+1 ≥ i by omega,show ¬ i ≤ d by omega]
end NetSlices

#print axioms NetSlices.down
#print axioms NetSlices.addr
#print axioms NetSlices.filter
#print axioms NetSlices.select
#print axioms NetSlices.clear
#print axioms NetSlices.same
#print axioms NetSlices.sides
