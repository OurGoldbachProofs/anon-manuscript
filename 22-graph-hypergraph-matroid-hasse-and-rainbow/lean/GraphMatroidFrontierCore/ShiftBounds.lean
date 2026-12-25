import GraphMatroidFrontierCore.ShiftAction
namespace GraphMatroidFrontier
open Function
open scoped Classical
variable {F : Type} [Field F] {s : Pattern F} {k : Twist F}

def dot (l x : V F) : F := l.1*x.1+l.2*x.2

def linearKit (s : Pattern F) : Kit s (F × F × V F) where
  sh a := ⟨fun x => a.1+dot a.2.2 x,fun y => a.2.1+dot a.2.2 y,
    fun z => a.1+a.2.1+dot a.2.2 z⟩
  ok a x y _ := by simp [dot]; ring
  row u v x := by simp [dot]; ring
  col u v y := by simp [dot]; ring

noncomputable def pureValue (w : {x // Pure s x} → F) (x : V F) : F :=
  if h : Pure s x then w ⟨x,h⟩ else 0

noncomputable def pureKit [Finite F] (f : Fiber k s) : Kit s ({x // Pure s x} → F) := by
  choose q hq using colHit f
  have eq (u : {x // Pure s x} → F) (x y : V F) (h : s x y) :
      pureValue u x = pureValue u (q y) := by
    by_cases a : Pure s x
    · rw [uniquePure f a h (hq y)]
    by_cases b : Pure s (q y)
    · rw [uniquePure f b (hq y) h]
    simp [pureValue,a,b]
  exact {
    sh := fun u => ⟨pureValue u,fun y => -pureValue u (q y),fun _ => 0⟩
    ok := fun u x y h => by simp [eq u x y h]
    row := fun u v x => by by_cases h : Pure s x <;> simp [pureValue,h]
    col := fun u v y => by by_cases h : Pure s (q y) <;> simp [pureValue,h,add_comm] }

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {t : Pattern (ZMod p)} {g : Twist (ZMod p)}

theorem manyPure (f : Fiber g t) {m : ℕ} (h : m ≤ Nat.card {x // Pure t x}) :
    p^m ∣ Nat.card (Fiber g t) := by
  have n := kitDvd g (pureKit f) (by
    intro w he
    funext x
    obtain ⟨y,hy⟩ := neighbor f x.val
    have hq := he.2.2 _ _ hy (by
      have hq := (pureKit f).ok w _ _ hy
      exact hq)
    change pureValue w x.val = 0 at hq
    simpa [pureValue,x.property] using hq)
  rw [Nat.card_fun,Nat.card_zmod] at n
  exact dvd_trans (pow_dvd_pow p h) n

theorem largeLine (hp : 3 ≤ p) (l : V K) (a : K) (hn : l ≠ 0)
    (bound : ∀ x, ¬Pure t x → a + dot l x = 0) :
    4 ≤ Nat.card {x // Pure t x} := by
  have build : ∃ m : V K → V K, Injective m ∧ ∀ x, a + dot l (m x) = x.1 := by
    by_cases h : l.1 = 0
    · have j : l.2 ≠ 0 := fun e => hn (Prod.ext h e)
      let m : V K → V K := fun x => (x.2,(x.1-a)/l.2)
      have hm (x : V K) : a + dot l (m x) = x.1 := by
        simp [dot,m,h,mul_div_cancel₀ _ j]
      exact ⟨m,fun x y e => Prod.ext (by rw [← hm x,← hm y,e]) (congrArg Prod.fst e),hm⟩
    · let m : V K → V K := fun x => ((x.1-a-l.2*x.2)/l.1,x.2)
      have hm (x : V K) : a + dot l (m x) = x.1 := by
        simp [dot,m,mul_div_cancel₀ _ h]
      exact ⟨m,fun x y e => Prod.ext (by rw [← hm x,← hm y,e]) (by have hh := congrArg Prod.snd e; exact hh),hm⟩
  obtain ⟨m,hi,he⟩ := build
  let e : Kˣ × K → {x // Pure t x} := fun x =>
    ⟨m (x.1,x.2),by
      by_contra hh
      exact x.1.ne_zero ((he (x.1,x.2)).symm.trans (bound _ hh))⟩
  have h := Nat.card_le_card_of_injective e (by
    intro x y h
    have h' : ((x.1 : K),x.2) = ((y.1 : K),y.2) := hi (congrArg Subtype.val h)
    exact Prod.ext (Units.ext (congrArg Prod.fst h')) (by have hh := congrArg Prod.snd h'; exact hh))
  rw [Nat.card_prod,Nat.card_zmod,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at h
  exact le_trans (by nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]) h

theorem fourShifts (hp : 3 ≤ p) (f : Fiber g t) : p^4 ∣ Nat.card (Fiber g t) := by
  by_cases h : 4 ≤ Nat.card {x // Pure t x}
  · exact manyPure f h
  have n := kitDvd g (linearKit t) (by
    rintro ⟨a,b,l⟩ he
    have h0 : ∀ x, ¬Pure t x → a + dot l x = 0 := he.1
    have hl : l = 0 := by by_contra hn; exact h (largeLine hp l a hn h0)
    subst l
    have hx : ∃ x, ¬Pure t x := by
      by_contra! hn
      have hc := Nat.card_le_card_of_injective (fun x => (⟨x,hn x⟩ : {x // Pure t x}))
        (fun _ _ e => congrArg Subtype.val e)
      rw [show Nat.card (V K) = p*p by simp [V]] at hc
      exact h (le_trans (by nlinarith) hc)
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := neighbor f x
    have ha := h0 x hx
    have hb := he.2.1 x y hy ha
    simp [linearKit,dot] at ha hb
    simp [ha,hb])
  simpa [V,Nat.card_prod,show p*(p*(p*p)) = p^4 by ring] using n

end GraphMatroidFrontier
