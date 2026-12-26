import GraphMatroidUltimateCore.CubeBridge

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}


variable {k : Twist (ZMod p)} {s : Pattern (ZMod p)}

theorem flatDotSurj (d : V K) (hd : d ≠ 0) : Surjective (dot d) := by
  intro y
  by_cases h : d.1 = 0
  · have h₂ : d.2 ≠ 0 := fun e => hd (Prod.ext h e)
    exact ⟨(0,y/d.2),by simp [dot,mul_div_cancel₀ _ h₂]⟩
  · exact ⟨(y/d.1,0),by simp [dot,mul_div_cancel₀ _ h]⟩

theorem flatMixedKit (hp : 5 ≤ p) (a : Fiber k s)
    (small : ¬p^8 ∣ Nat.card (Fiber k s))
    (R C S : (K → K) → V K → K)
    (ok : ∀ w x y, s x y → R w x + C w y = S w (x+y))
    (row : ∀ u v x, R (u+v) x = R u x + R v x)
    (col : ∀ u v y, C (u+v) y = C u y + C v y)
    (base : (∀ w x, R w x = 0) ∨ (∀ w z, S w z = 0))
    (inj : ∀ w, (∀ x, R w x = 0) → (∀ y, C w y = 0) → w = 0) : False := by
  let d : Kit s ((K → K) × K × V K) := {
    sh := fun u => ⟨fun x => u.2.1 + dot u.2.2 x + R u.1 x,
      fun y => dot u.2.2 y + C u.1 y,
      fun z => u.2.1 + dot u.2.2 z + S u.1 z⟩
    ok := by
      intro u x y h
      simp only [dot,Prod.fst_add,Prod.snd_add]
      rw [← ok _ _ _ h]
      ring
    row := by intros; simp [row,dot]; ring
    col := by intros; simp [col,dot]; ring }
  have b := kitDvd k d (by
    rintro ⟨w,u,l⟩ he
    have e : u = 0 ∧ l = 0 := by
      rcases base with h|h
      · apply cubeAffine hp a small u l false
        intro x hn
        refine ⟨x,?_,rfl⟩
        by_contra h'
        exact hn (by simpa [d,h] using he.1 x h')
      · apply cubeAffine hp a small u l true
        intro z hn
        obtain ⟨x,y,hxy,rfl⟩ := symHit a z
        refine ⟨x,?_,by simpa using hxy⟩
        by_contra h'
        have hz : (d.sh (w,u,l)).z (x+y) = 0 := by
          rw [← d.ok _ _ _ hxy,he.2.1 _ _ hxy (he.1 x h'),he.1 x h',add_zero]
        exact hn (by simpa [d,h] using hz)
    obtain ⟨rfl,rfl⟩ := e
    have hr (x : V K) : (d.sh (w,0,0)).r x = 0 := by
      rcases base with h|h
      · simp [d,h,dot]
      · obtain ⟨y,hxy⟩ := neighbor a x
        apply he.2.2 x y hxy
        rw [d.ok _ _ _ hxy]
        simp [d,h,dot]
    have hw : w = 0 := by
      apply inj
      · intro x
        simpa [d,dot] using hr x
      · intro y
        obtain ⟨x,hxy⟩ := colHit a y
        simpa [d,dot] using he.2.1 x y hxy (hr x)
    rw [hw]
    rfl)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,show Nat.card (V K)=p^2 by simp [V,pow_two],
    Nat.card_zmod,← pow_succ',← pow_add] at b
  exact small (dvd_trans (pow_dvd_pow p (by omega : 8 ≤ p+3)) b)

theorem flatMixedSpread (hp : 5 ≤ p) (a : Fiber k s)
    (small : ¬p^8 ∣ Nat.card (Fiber k s)) : spreadPattern s := by
  intro d hd
  have sur := flatDotSurj d hd
  refine ⟨?_,?_,?_⟩
  · by_contra! he
    choose r hr using neighbor a
    apply flatMixedKit hp a small (fun w x => -w (dot d (r x))) (fun w y => w (dot d y))
      (fun _ _ => 0) _ _ _ (.inr (fun _ _ => rfl))
    · intro w _ h
      funext i
      obtain ⟨y,rfl⟩ := sur i
      exact h y
    · intro w x y h
      rw [he _ _ _ (hr x) h,neg_add_cancel]
    · intros
      simp [add_comm]
    · intros
      rfl
  · by_contra! he
    choose r hr using colHit a
    apply flatMixedKit hp a small (fun w x => w (dot d x)) (fun w y => -w (dot d (r y)))
      (fun _ _ => 0) _ _ _ (.inr (fun _ _ => rfl))
    · intro w h _
      funext i
      obtain ⟨x,rfl⟩ := sur i
      exact h x
    · intro w x y h
      rw [he _ _ _ h (hr y),add_neg_cancel]
    · intros
      rfl
    · intros
      simp [add_comm]
  · by_contra! he
    choose r c hr hc using symHit a
    apply flatMixedKit hp a small (fun _ _ => 0) (fun w y => w (dot d y))
      (fun w z => w (dot d (c z))) _ _ _ (.inl (fun _ _ => rfl))
    · intro w _ h
      funext i
      obtain ⟨y,rfl⟩ := sur i
      exact h y
    · intro w x y h
      have e : dot d x = dot d (r (x+y)) := by
        apply he (x+y)
        · simpa using h
        · rw [show x+y-r (x+y) = c (x+y) by rw [sub_eq_iff_eq_add',hc]]
          exact hr _
      have hu := congrArg Prod.fst (hc (x+y))
      have hv := congrArg Prod.snd (hc (x+y))
      rw [zero_add]
      congr 1
      simp only [dot,Prod.fst_add,Prod.snd_add] at hu hv e ⊢
      linear_combination -e - d.1*hu - d.2*hv
    · intros
      simp
    · intros
      rfl

theorem flatBad (hp : 5 ≤ p) :
    p^8 ∣ Nat.card {f : FlatMap p // ¬spreadPattern (pattern f)} := by
  let X := {f : FlatMap p // ¬spreadPattern (pattern f)}
  apply dvdFibers (fun f : X => pattern f.val)
  intro s
  by_cases hs : spreadPattern s
  · have : IsEmpty {f : X // pattern f.val = s} := ⟨fun f =>
      f.val.property (by rw [f.property]; exact hs)⟩
    simp
  · let e : {f : X // pattern f.val = s} ≃ Fiber (factor 0 0) s :=
      ⟨fun f => ⟨f.val.val,f.property⟩,
       fun f => ⟨⟨f.val,by rw [f.property]; exact hs⟩,f.property⟩,
       fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e]
    by_contra hn
    have : Nonempty (Fiber (factor 0 0) s) := by
      by_contra! he
      exact hn (by simp)
    exact hs (flatMixedSpread hp this.some hn)

end
end GraphMatroidUltimate
