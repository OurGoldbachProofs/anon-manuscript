import GraphMatroidFrontierCore.Parabola
namespace GraphMatroidFrontier
open Function
variable {p : ℕ} [Fact p.Prime]
variable {t : Pattern (ZMod p)} {g : Twist (ZMod p)}
local notation "K" => ZMod p

theorem quadraticKitBound (hp : 3 ≤ p) (f : Fiber g t) (imp : ∀ x, ¬Pure t x)
    (r : V K → K) (d : K) (l : V K)
    (fit : ∀ x y, t x y → r x + ((1+d)*y.2^2-dot l y) = d*(x+y).2^2) :
    p^5 ∣ Nat.card (Fiber g t) := by
  let D : Kit t (K × K × K × V K) := {
    sh := fun u =>
      ⟨fun x => u.2.1+dot u.2.2.2 x + u.1*r x,
       fun y => u.2.2.1+dot u.2.2.2 y + u.1*((1+d)*y.2^2-dot l y),
       fun z => u.2.1+u.2.2.1+dot u.2.2.2 z + u.1*(d*z.2^2)⟩
    ok := fun u x y h => by
      have he := fit x y h
      simp only [dot,Prod.fst_add,Prod.snd_add] at he ⊢
      linear_combination u.1 * he
    row := fun u v x => by simp [dot]; ring
    col := fun u v y => by simp [dot]; ring }
  have n := kitDvd g D (by
    rintro ⟨m,a,b,w⟩ he
    have hc (y : V K) : b+dot w y+m*((1+d)*y.2^2-dot l y) = 0 := by
      obtain ⟨x,h⟩ := colHit f y
      exact he.2.1 x y h (he.1 x (imp x))
    have hz (z : V K) : a+b+dot w z+m*(d*z.2^2) = 0 := by
      obtain ⟨x,y,h,rfl⟩ := symHit f z
      change (D.sh (m,a,b,w)).z (x+y) = 0
      rw [← D.ok _ x y h,he.2.1 x y h (he.1 x (imp x)),he.1 x (imp x),add_zero]
    have H (i : K) : m*(i^2-l.2*i)-a = 0 := by
      have c := hc (0,i)
      have e := hz (0,i)
      simp only [dot] at c e
      linear_combination c-e
    have hm : m = 0 := by
      apply mul_left_cancel₀ (twoUnit hp)
      linear_combination H 1 + H (-1) - 2*H 0
    subst m
    obtain ⟨rfl,rfl⟩ := zeroAffine b w (by simpa using hc)
    have ha : a = 0 := by simpa [dot] using hz (0,0)
    rw [ha]
    rfl)
  simpa [V,show p*(p*(p*(p*p))) = p^5 by ring] using n

theorem fifth (hp : 3 ≤ p) (f : Fiber g t) (ht : rigid t) (hc : Tight t) :
    p^5 ∣ Nat.card (Fiber g t) := by
  obtain ⟨B,v,d,rel,hs,step⟩ := graphForm ht hc
  by_cases pure : ∃ x, Pure t x
  · obtain ⟨x,hx⟩ := pure
    have hall (y : V K) : Pure t y := by
      intro a b ha hb
      have e (c) (h : t y c) : t x (c-B y+B x) := by
        rw [rel,add_sub_cancel_right]
        exact (rel _ _).mp h
      exact sub_left_inj.mp (add_right_cancel (hx _ _ (e a ha) (e b hb)))
    apply manyPure f
    have hb := Nat.card_le_card_of_injective (fun x => (⟨x,hall x⟩ : {x // Pure t x}))
        (fun _ _ e => congrArg Subtype.val e)
    rw [show Nat.card (V K) = p*p by simp [V]] at hb
    exact le_trans (by nlinarith) hb
  push Not at pure
  obtain ⟨l,c,h⟩ := parabola hp f v step
  refine quadraticKitBound hp f pure (fun x => (d+d^2)*x.2^2+dot l (B x)-c) d l ?_
  intro x y hy
  have hh := h _ ((rel _ _).mp hy)
  simp only [dot,Prod.fst_sub,Prod.snd_sub,Prod.snd_add,hs] at hh ⊢
  linear_combination hh

theorem orbitNontrivial (hp : 3 ≤ p) (f : Fiber g t) :
    1 < Nat.card ((frames _).block t) := by
  by_contra! h
  let b := (frames _).block t
  let u : Unit → b := fun _ => ⟨t,(frames _).inBlock t⟩
  have hi : Injective u := fun _ _ _ => Subsingleton.elim _ _
  have hh (v : V K) : slide v t = t := by
    obtain ⟨_,e⟩ := (hi.bijective_of_nat_card_le (by simpa using h)).surjective
      ⟨slide v t,slide_mem t v⟩
    exact (congrArg Subtype.val e).symm
  obtain ⟨y,hy⟩ := neighbor f 0
  have all (w : V K) : t 0 w := by
    have e : t 0 (y+(w-y)) = t 0 y := congrFun (congrFun (hh (w-y)) 0) y
    simpa using e.mpr hy
  have hle := Nat.card_le_card_of_injective (fun x => (⟨x,all x⟩ : {y // t 0 y}))
    (fun _ _ e => congrArg Subtype.val e)
  have q : p*p ≤ p := by simpa [V] using hle.trans (rowSize f 0)
  nlinarith

theorem seventh (hp : 3 ≤ p) (k : Twist K) (cov : Compatible k) :
    p^7 ∣ Nat.card (MapSet k) := by
  refine (frames _).byBlocks pattern _ (transport k cov) (fun s => ?_)
  change p^7 ∣ Nat.card ((frames _).block s) * Nat.card (Fiber k s)
  by_cases hn : Nonempty (Fiber k s)
  case neg =>
    have : IsEmpty (Fiber k s) := not_nonempty_iff.mp hn
    simp only [Nat.card_of_isEmpty,mul_zero,dvd_zero]
  obtain ⟨f⟩ := hn
  obtain ⟨j,_,hj⟩ := block_power s
  rw [hj]
  have factor (m n : ℕ) (he : m+n = 7) (hb : m ≤ j) (hf : p^n ∣ Nat.card (Fiber k s)) :
      p^7 ∣ p^j * Nat.card (Fiber k s) := by
    rw [← he,pow_add]
    exact mul_dvd_mul (pow_dvd_pow p hb) hf
  by_cases hr : rigid s
  case neg =>
    apply factor 1 6 rfl _ (periodBound hp f hr)
    by_contra! h
    have h0 := orbitNontrivial hp f
    rw [hj,show j=0 by omega,pow_zero] at h0
    exact (lt_irrefl _ h0)
  by_cases h : 3 ≤ j
  · exact factor 3 4 rfl h (fourShifts hp f)
  let a : V K → (frames _).block s := fun x => ⟨slide x s,slide_mem s x⟩
  have hi : Injective a := fun _ _ e => hr (congrArg Subtype.val e)
  have hb : Bijective a := hi.bijective_of_nat_card_le (by
    rw [hj,show Nat.card (V K) = p^2 by simp [V,pow_two]]
    exact Nat.pow_le_pow_right (by omega) (by omega))
  have eq : p^2 = p^j := by
    rw [← hj,← Nat.card_eq_of_bijective a hb]
    simp [V,pow_two]
  rw [← eq,show (7 : ℕ) = 2+5 from rfl,pow_add]
  apply mul_dvd_mul_left
  apply fifth hp f hr
  intro u
  obtain ⟨b,e⟩ := hb.surjective ⟨rotate u s,u,rfl⟩
  exact ⟨b,(congrArg Subtype.val e).symm⟩

end GraphMatroidFrontier
