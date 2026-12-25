import GraphMatroidFrontierCore.ShiftBounds
namespace GraphMatroidFrontier
open Function
variable {p : ℕ} [Fact p.Prime]
variable {t : Pattern (ZMod p)} {g : Twist (ZMod p)}
local notation "K" => ZMod p

theorem rowSize (f : Fiber g t) (x : V K) : Nat.card {y // t x y} ≤ p := by
  let a : K → {y // t x y} := fun i => ⟨_,onSupport f (x,i)⟩
  have h : Surjective a := by
    rintro ⟨y,h⟩
    rw [← f.property] at h
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,rfl⟩
  simpa using Nat.card_le_card_of_surjective a h

theorem exhaustRow (f : Fiber g t) {x : V K} (b : K → V K)
    (hi : Injective b) (hb : ∀ i, t x (b i)) (y : V K) (hy : t x y) : ∃ i, b i = y := by
  let a : K → {y // t x y} := fun i => ⟨b i,hb i⟩
  have ha : Injective a := fun _ _ h => hi (congrArg Subtype.val h)
  obtain ⟨i,e⟩ := (ha.bijective_of_nat_card_le (by simpa using rowSize f x)).surjective ⟨y,hy⟩
  exact ⟨i,congrArg Subtype.val e⟩

theorem fullProgression (f : Fiber g t) {x : V K} (b : K → V K)
    (hi : Injective b) (hb : t x (b 0)) (step : ∀ i, t x (b i) → t x (b (i+1)))
    (y : V K) (hy : t x y) : ∃ i, b i = y := by
  apply exhaustRow f b hi _ y hy
  intro i
  have h (n : ℕ) : t x (b n) := by
    induction n with
    | zero => simpa using hb
    | succ n ih => rw [Nat.cast_succ]; exact step _ ih
  simpa using h i.val

theorem zeroAffine {F : Type} [Field F] (a : F) (l : V F)
    (h : ∀ x, a + dot l x = 0) : a = 0 ∧ l = 0 := by
  have h0 : a = 0 := by simpa [dot] using h (0,0)
  exact ⟨h0, Prod.ext (by simpa [dot,h0] using h (1,0))
      (by simpa [dot,h0] using h (0,1))⟩

theorem periodStructure (f : Fiber g t) (hn : ¬rigid t) :
    (∀ x, ¬Pure t x) ∧ ∃ l : V K → K, Surjective l ∧ ∃ r : V K → K, ∀ x y, t x y → r x = l y := by
  obtain ⟨v,hv,h⟩ := periodic hn
  have imp (x : V K) : ¬Pure t x := by
    intro hp
    obtain ⟨y,hy⟩ := neighbor f x
    exact hv (add_left_cancel ((hp _ _ (h x y hy) hy).trans (add_zero y).symm))
  let l := fun y : V K => v.1*y.2-v.2*y.1
  have sur : Surjective l := by
    intro a
    by_cases e : v.1 = 0
    · have he : v.2 ≠ 0 := fun w => hv (Prod.ext e w)
      exact ⟨(-a/v.2,0),by simp [l,mul_div_cancel₀ _ he]⟩
    exact ⟨(0,a/v.1),by simp [l,mul_div_cancel₀ _ e]⟩
  choose m hm using neighbor f
  refine ⟨imp,l,sur,l ∘ m,fun x y hy => ?_⟩
  let b : K → V K := fun i => ((m x).1+i*v.1,(m x).2+i*v.2)
  have hi : Injective b := by
    intro u w e
    by_contra ne
    apply hv
    apply Prod.ext
    · have q := congrArg Prod.fst e
      exact (mul_eq_zero.mp (show (u-w)*v.1=0 by rw [sub_mul]; exact sub_eq_zero.mpr (add_left_cancel (show (m x).1+u*v.1 = (m x).1+w*v.1 from q)))).resolve_left (sub_ne_zero.mpr ne)
    · have q := congrArg Prod.snd e
      exact (mul_eq_zero.mp (show (u-w)*v.2=0 by rw [sub_mul]; exact sub_eq_zero.mpr (add_left_cancel (show (m x).2+u*v.2 = (m x).2+w*v.2 from q)))).resolve_left (sub_ne_zero.mpr ne)
  have step (i : K) : t x (b i) → t x (b (i+1)) := by
    have e : b (i+1) = b i + v := by ext <;> simp [b] <;> ring
    rw [e]
    exact h x _
  obtain ⟨i,rfl⟩ := fullProgression f b hi (by simpa [b] using hm x) step y hy
  simp [l,b]
  ring

theorem periodBound (hp : 3 ≤ p) (f : Fiber g t) (hn : ¬rigid t) :
    p^6 ∣ Nat.card (Fiber g t) := by
  obtain ⟨imp,l,sur,r,hr⟩ := periodStructure f hn
  let d : Kit t ((K → K) × K × V K) := {
    sh := fun u => ⟨fun x => dot u.2.2 x - u.1 (r x),
      fun y => u.2.1+dot u.2.2 y + u.1 (l y),fun z => u.2.1+dot u.2.2 z⟩
    ok := fun u x y h => by simp [dot,hr x y h]; ring
    row := fun u v x => by simp [dot]; ring
    col := fun u v y => by simp [dot]; ring }
  have n := kitDvd g d (by
    rintro ⟨w,a,b⟩ he
    have hz (z : V K) : a + dot b z = 0 := by
      obtain ⟨x,y,h,rfl⟩ := symHit f z
      change (d.sh (w,a,b)).z (x+y) = 0
      rw [← d.ok _ x y h,he.2.1 x y h (he.1 x (imp x)),he.1 x (imp x),add_zero]
    obtain ⟨rfl,rfl⟩ := zeroAffine a b hz
    have hw : w = 0 := by
      funext i
      obtain ⟨y,rfl⟩ := sur i
      obtain ⟨x,h⟩ := colHit f y
      simpa [d,dot] using he.2.1 x y h (he.1 x (imp x))
    rw [hw]
    rfl)
  have h : Nat.card ((K → K) × K × V K) = p^(p+3) := by
    simp [V,pow_add]
    ring
  rw [h] at n
  exact dvd_trans (pow_dvd_pow p (by omega : 6 ≤ p+3)) n
end GraphMatroidFrontier
