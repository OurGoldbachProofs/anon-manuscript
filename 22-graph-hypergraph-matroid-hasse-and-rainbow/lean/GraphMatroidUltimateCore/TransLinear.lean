import GraphMatroidUltimateCore.CubeBridge

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def transDet (g : PlaneMat K) := g.1*g.2.2.2 - g.2.1*g.2.2.1
def transPlus (g : PlaneMat K) : PlaneMat K := (g.1+1,g.2.1,g.2.2.1,g.2.2.2+1)

theorem transPlusAct (g : PlaneMat K) (x : V K) :
    planeApply (transPlus g) x = x + planeApply g x := by
  ext <;> simp [transPlus,planeApply] <;> ring

theorem transApplyAdd (g : PlaneMat K) (x y : V K) :
    planeApply g (x+y) = planeApply g x + planeApply g y := by
  ext <;> simp [planeApply] <;> ring

theorem transApplyZero (g : PlaneMat K) : planeApply g 0 = 0 := by
  ext <;> simp [planeApply]

theorem transDotOnto (d : V K) (hd : d ≠ 0) : Surjective (dot d) := by
  intro t
  by_cases h : d.1 = 0
  · have h' : d.2 ≠ 0 := fun e => hd (Prod.ext h e)
    exact ⟨(0,t/d.2),by simp [dot,mul_div_cancel₀ _ h']⟩
  exact ⟨(t/d.1,0),by simp [dot,mul_div_cancel₀ _ h]⟩

theorem transDotAdd (d x y : V K) : dot d (x+y) = dot d x + dot d y := by
  simp [dot]
  ring

theorem transApplyBij (g : PlaneMat K) (hg : transDet g ≠ 0) : Bijective (planeApply g) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have e := congrArg Prod.fst h
  have f := congrArg Prod.snd h
  simp only [planeApply] at e f
  refine Prod.ext (mul_left_cancel₀ hg ?_) (mul_left_cancel₀ hg ?_)
  · unfold transDet
    linear_combination g.2.2.2 * e - g.2.1 * f
  · unfold transDet
    linear_combination g.1 * f - g.2.2.1 * e

theorem transSpanIff (Y : K → V K) :
    frequencySpanning Y ↔ ∀ d : V K, d ≠ 0 → ∃ i j, dot d (Y i) ≠ dot d (Y j) := by
  constructor
  · intro sp d hd
    by_contra! con
    apply sp
    by_cases h : d.2 = 0
    · have ne : d.1 ≠ 0 := fun e => hd (Prod.ext e h)
      refine ⟨(none,(Y 0).1),fun i => ?_⟩
      change (Y i).1 = _
      exact mul_left_cancel₀ ne (by simpa [dot,h] using con i 0)
    let m := -d.1/d.2
    refine ⟨(some m,(Y 0).2-m*(Y 0).1),fun i => ?_⟩
    change (Y i).2-m*(Y i).1 = _
    apply mul_left_cancel₀ h
    have f (x : V K) : d.2*(x.2-m*x.1) = dot d x := by
      unfold m dot
      field_simp
      ring
    rw [f,f,con i 0]
  · rintro h ⟨⟨s,c⟩,hc⟩
    cases s with
    | none =>
      obtain ⟨i,j,ne⟩ := h (1,0) (by simp)
      have e (x : K) : (Y x).1 = c := hc x
      exact ne (by simp [dot,e])
    | some m =>
      obtain ⟨i,j,ne⟩ := h (-m,1) (by simp)
      have e (x : K) : (Y x).2 - m*(Y x).1 = c := hc x
      apply ne
      simp only [dot]
      linear_combination e i - e j

theorem transCross (g : PlaneMat K) (hg : transDet g ≠ 0) (Y : K → V K)
    (sp : frequencySpanning Y) (d : V K) (hd : d ≠ 0) :
    ∃ x y i j, planeApply g x + Y i = 0 ∧ planeApply g y + Y j = 0 ∧ dot d x ≠ dot d y := by
  let e : V K := (d.1*g.2.2.2-d.2*g.2.2.1,d.2*g.1-d.1*g.2.1)
  have h (x : V K) : dot e (planeApply g x) = transDet g * dot d x := by
    simp [dot,planeApply,e,transDet]
    ring
  have he : e ≠ 0 := by
    intro z
    obtain ⟨x,hx⟩ := transDotOnto d hd 1
    have hh := h x
    rw [hx,mul_one] at hh
    exact hg (hh.symm.trans (by simp [z,dot]))
  obtain ⟨i,j,ne⟩ := (transSpanIff Y).mp sp e he
  obtain ⟨x,hx⟩ := (transApplyBij g hg).surjective (-Y i)
  obtain ⟨y,hy⟩ := (transApplyBij g hg).surjective (-Y j)
  refine ⟨x,y,i,j,by rw [hx,neg_add_cancel],by rw [hy,neg_add_cancel],fun hh => ne ?_⟩
  have eq := (h x).trans ((congrArg (transDet g * ·) hh).trans (h y).symm)
  rw [hx,hy] at eq
  have aux (v : V K) : dot e (-v) = -dot e v := by simp [dot,add_comm]
  simpa only [aux,neg_inj] using eq

theorem transGrid {P : V K → Prop} (h0 : P 0)
    (he : ∀ x, P x → P (x+(1,0))) (hf : ∀ x, P x → P (x+(0,1))) : ∀ x, P x := by
  have left (n : ℕ) : P (n,0) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact h0
    | succ n ih =>
      have e : ((n,0) : V K) + ((1,0) : V K) = ((↑(n+1 : ℕ) : K),0) := by ext <;> simp
      rw [← e]
      exact he _ ih
  have both (n m : ℕ) : P (n,m) := by
    induction m with
    | zero => simpa using left n
    | succ m ih =>
      have e : ((n,m) : V K) + (0,1) = ((n : K),(↑(m+1 : ℕ) : K)) := by ext <;> simp
      rw [← e]
      exact hf _ ih
  rintro ⟨x,y⟩
  simpa using both x.val y.val

theorem transRegular (g : PlaneMat K) (z : ∀ x, planeApply g x = 0 → x = 0) :
    transDet g ≠ 0 := by
  intro e
  unfold transDet at e
  have h := z (g.2.1,-g.1) (Prod.ext (by simp [planeApply]; ring)
    (by simp [planeApply]; linear_combination -e))
  have k := z (g.2.2.2,-g.2.2.1) (Prod.ext (by simp [planeApply]; linear_combination e)
    (by simp [planeApply]; ring))
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,neg_eq_zero] at h k
  have a := z (1,0) (by ext <;> simp [planeApply,h.2,k.2])
  simp at a

end
end GraphMatroidUltimate
