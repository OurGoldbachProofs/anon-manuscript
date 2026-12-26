import GraphMatroidUltimateCore.CubeGroupDefs

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {k : Twist (ZMod p)} {s : Pattern (ZMod p)}

theorem cubeAffine (hp : 5 ≤ p) (f : Fiber k s)
    (small : ¬p^8 ∣ Nat.card (Fiber k s)) (u : K) (l : V K)
    (symb : Bool) (e : ∀ z, u + dot l z ≠ 0 → ∃ x, Pure s x ∧ (if symb then s x (z-x) else z=x)) :
    u = 0 ∧ l = 0 := by
  apply zeroAffine
  by_contra! ne
  obtain ⟨a,ha⟩ := ne
  classical
  let I := {z : V K // u + dot l z ≠ 0}
  let m (z : V K) : Bool × I :=
    if he : u + dot l z = 0 then (true,⟨a+a-z,by
      intro h
      apply ha
      apply mul_left_cancel₀ (twoUnit (show 3 ≤ p by omega))
      simp only [dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at h he ⊢
      linear_combination h + he⟩) else (false,⟨z,he⟩)
  have mi : Injective m := by
    intro z z' he
    dsimp [m] at he
    split at he <;> split at he <;> simp at he
    · exact sub_right_inj.mp (congrArg Subtype.val he)
    · exact congrArg Subtype.val he
  have H := Nat.card_le_card_of_injective m mi
  rw [show Nat.card (V K)=p*p by simp [V],Nat.card_prod,show Nat.card Bool=2 by simp] at H
  have many : 8 ≤ Nat.card I := by nlinarith
  apply small
  apply manyPure f
  apply many.trans
  choose t ht using fun z : I => e z.val z.property
  let j : I → {x // Pure s x} := fun z => ⟨t z,(ht z).1⟩
  apply Nat.card_le_card_of_injective j
  intro z z' he
  have et : t z = t z' := congrArg Subtype.val he
  have hs := (ht z').2
  rw [← et] at hs
  apply Subtype.ext
  have hs' := (ht z).2
  cases symb with
  | false => exact hs'.trans hs.symm
  | true => exact sub_left_inj.mp ((ht z).1 _ _ hs' hs)

theorem cubeMixedHeight (hp : 5 ≤ p) (f : Fiber k s)
    (small : ¬p^8 ∣ Nat.card (Fiber k s)) :
    ∃ x y z : V K, s x y ∧ s x z ∧ y.2 ≠ z.2 := by
  by_contra! eq
  choose r hr using neighbor f
  let d : Kit s ((K → K) × K × V K) := {
    sh := fun w =>
      ⟨fun x => dot w.2.2 x + w.2.1 - w.1 (r x).2,
       fun y => dot w.2.2 y + w.1 y.2,fun z => w.2.1 + dot w.2.2 z⟩
    ok := by
      intro w x y h
      simp only [eq _ _ _ (hr x) h,dot,Prod.fst_add,Prod.snd_add]
      ring
    row := by intros; simp [dot]; ring
    col := by intros; simp [dot]; ring }
  have b := kitDvd k d (by
    rintro ⟨w,u,l⟩ he
    have hh (x y : V K) (h : s x y) (hn : ¬Pure s x) : u + dot l (x+y) = 0 := by
      change (d.sh (w,u,l)).z (x+y) = 0
      rw [← d.ok _ x y h,he.2.1 _ _ h (he.1 _ hn),he.1 _ hn,add_zero]
    obtain ⟨rfl,rfl⟩ := cubeAffine hp f small u l true (by
      intro z hn
      obtain ⟨x,y,h,rfl⟩ := symHit f z
      exact ⟨x,by by_contra e; exact hn (hh _ _ h e),by simpa using h⟩)
    have hw : w = 0 := by
      funext i
      obtain ⟨x,h⟩ := colHit f (0,i)
      have j := he.2.2 x _ h (by rw [d.ok _ _ _ h]; simp [d,dot])
      simpa [d,dot] using he.2.1 _ _ h j
    rw [hw]; rfl)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,show Nat.card (V K)=p^2 by simp [V,pow_two],
    Nat.card_zmod,← pow_succ',← pow_add] at b
  exact small (dvd_trans (pow_dvd_pow p (by omega : 8 ≤ p+3)) b)

end GraphMatroidUltimate
