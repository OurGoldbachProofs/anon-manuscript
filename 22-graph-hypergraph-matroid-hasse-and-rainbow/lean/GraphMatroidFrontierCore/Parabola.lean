import GraphMatroidFrontierCore.Lines
namespace GraphMatroidFrontier
open Function
variable {p : ℕ} [Fact p.Prime]
variable {t : Pattern (ZMod p)} {g : Twist (ZMod p)}
local notation "K" => ZMod p

theorem twoUnit (hp : 3 ≤ p) : (2 : K) ≠ 0 := by
  have h : (2 : ℕ) % p = 2 := Nat.mod_eq_of_lt hp
  have he : ((2 : ℕ) : K) ≠ 0 := by
    intro e
    have q := congrArg ZMod.val e
    rw [ZMod.val_natCast,h,ZMod.val_zero] at q
    contradiction
  simpa using he

theorem parabola (hp : 3 ≤ p) (f : Fiber g t) (v : V K)
    (step : ∀ y, t 0 y → t 0 (loc 1 v y)) :
    ∃ l : V K, ∃ c : K, ∀ y, t 0 y → y.2^2 = dot l y + c := by
  have hn := twoUnit hp
  by_cases hv : v.2 = 0
  · by_cases hf : ∀ y, t 0 y → y.2 + v.1 = 0
    · refine ⟨0,v.1^2,fun y hy => ?_⟩
      have hh : y.2 = -v.1 := eq_neg_of_add_eq_zero_left (hf y hy)
      simp [dot,hh]
    push Not at hf
    obtain ⟨a,ha,h⟩ := hf
    let b : K → V K := fun i => (a.1+i*(a.2+v.1),a.2)
    have hi : Injective b := by
      intro i j e
      exact mul_right_cancel₀ h (add_left_cancel
        (show a.1+i*(a.2+v.1)=a.1+j*(a.2+v.1) from congrArg Prod.fst e))
    have hs (i : K) : t 0 (b i) → t 0 (b (i+1)) := by
      have he : b (i+1) = loc 1 v (b i) := by ext <;> simp [loc,skew,b,hv]; ring
      rw [he]
      exact step _
    refine ⟨0,a.2^2,fun y hy => ?_⟩
    obtain ⟨i,rfl⟩ := fullProgression f b hi (by simpa [b] using ha) hs y hy
    simp [dot,b]
  obtain ⟨a,ha⟩ := neighbor f 0
  let b : K → V K := fun i =>
    (a.1+i*(a.2+v.1)+i*(i-1)*v.2/2,a.2+i*v.2)
  have hi : Injective b := by
    intro i j e
    exact mul_right_cancel₀ hv (add_left_cancel
      (show a.2+i*v.2=a.2+j*v.2 from congrArg Prod.snd e))
  have hs (i : K) : t 0 (b i) → t 0 (b (i+1)) := by
    have he : b (i+1) = loc 1 v (b i) := by
      ext <;> simp [loc,skew,b]
      · field_simp
        ring
      · ring
    rw [he]
    exact step _
  let l : V K := (2*v.2,v.2-2*v.1)
  refine ⟨l,a.2^2-dot l a,fun y hy => ?_⟩
  obtain ⟨i,rfl⟩ := fullProgression f b hi (by simpa [b] using ha) hs y hy
  simp [b,dot,l]
  field_simp
  ring

theorem additiveScalar (B : V K → V K) (add : ∀ x y, B (x+y) = B x + B y)
    (x : V K) (a : K) : B (a*x.1,a*x.2) = (a*(B x).1,a*(B x).2) := by
  have z : B 0 = 0 := by simpa using add 0 0
  have h (n : ℕ) : B (n*x.1,n*x.2) = (n*(B x).1,n*(B x).2) := by
    induction n with
    | zero => simpa using! z
    | succ n ih =>
      have hp' : (((n+1 : ℕ) : K)*x.1,((n+1 : ℕ) : K)*x.2) = (n*x.1,n*x.2)+x := by
        ext <;> simp [add_mul]
      rw [hp',add,ih]
      ext <;> simp [add_mul]
  simpa using h a.val

def Tight (t : Pattern K) : Prop := ∀ g : Frame K, ∃ b, rotate g t = slide b t

theorem graphForm (ht : rigid t) (hc : Tight t) :
    ∃ B : V K → V K, ∃ v : V K, ∃ d : K,
    (∀ x y, t x y ↔ t 0 (y-B x)) ∧ (∀ x, (B x).2 = d*x.2) ∧
      (∀ y, t 0 y → t 0 (loc 1 v y)) := by
  choose B hb using fun a => hc (0,a,0)
  let L := fun a => -B a
  have tr (a x y : V K) : t (x+a) (y+L a) = t x y := by
    have h := congrFun (congrFun (hb a) x) (y+L a)
    simpa [rotate,slide,loc,skew,L] using! h
  have uq (a b : V K) (h : ∀ x y, t (x+a) (y+b) = t x y) : b = L a := by
    apply ht
    funext x y
    obtain ⟨x,rfl⟩ : ∃ u, u+a=x := ⟨x-a,sub_add_cancel x a⟩
    exact (h x y).trans (tr a x y).symm
  have add (a b : V K) : L (a+b) = L a + L b := by
    symm
    apply uq
    intro x y
    rw [← add_assoc,← add_assoc,tr,tr]
  obtain ⟨b,hb'⟩ := hc (1,0,0)
  let v := -skew 1 b
  have hs (x y : V K) : t (skew 1 x) (loc 1 v y) = t x y := by
    have e : loc 1 v y = skew 1 (y-b) := by ext <;> simp [loc,skew,v] <;> ring
    rw [e]
    simpa [rotate,slide,loc] using congrFun (congrFun hb' x) (y-b)
  have comm (a : V K) : skew 1 (L a) = L (skew 1 a) := by
    apply uq
    intro x y
    obtain ⟨u,hu⟩ := (loc_bij 1 0).surjective x
    have ex : x = skew 1 u := by simpa [loc] using hu.symm
    obtain ⟨w,rfl⟩ := (loc_bij 1 v).surjective y
    rw [ex,show skew 1 u + skew 1 a = skew 1 (u+a) by ext <;> simp [skew]; ring,
      show loc 1 v w + skew 1 (L a) = loc 1 v (w+L a) by ext <;> simp [loc,skew] <;> ring,
      hs,hs,tr]
  refine ⟨L,v,(L (1,0)).1,?_,?_,fun y hy => ?_⟩
  · intro x y
    simpa using (tr x 0 (y-L x)).to_iff
  · intro x
    have e := comm x
    rw [show skew 1 x = x + (x.2*1,x.2*0) by ext <;> simp [skew],add,
      additiveScalar L add (1,0) x.2] at e
    simpa [skew,mul_comm] using congrArg Prod.fst e
  · have h : skew 1 (0 : V K) = 0 := by ext <;> simp [skew]
    rw [← h]
    exact (hs 0 y).mpr hy
end GraphMatroidFrontier
