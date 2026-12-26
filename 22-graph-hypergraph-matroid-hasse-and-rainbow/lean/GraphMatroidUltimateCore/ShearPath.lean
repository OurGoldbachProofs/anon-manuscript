import GraphMatroidUltimateCore.ShearPotential

/-! Coordinates for the two commuting generators and their labelled orbits. -/

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def shearTrack (z : ShearChart p) (q y : V K) : V K :=
  (y.1+z.d*q.1+q.2*(y.2+z.γ)+z.δ*q.2*(q.2-1)/2,y.2+z.δ*q.2)

theorem shearTrack_zero (z : ShearChart p) (y : V K) : shearTrack z 0 y = y := by
  simp [shearTrack]

theorem shearTrack_T (z : ShearChart p) (q y : V K) :
    shearTrack z (q+(1,0)) y = loc 0 (z.d,0) (shearTrack z q y) := by
  simp [shearTrack,loc,skew]
  ring

theorem shearTrack_L (hp : 5 ≤ p) (z : ShearChart p) (q y : V K) :
    shearTrack z (q+(0,1)) y = loc 1 (z.γ,z.δ) (shearTrack z q y) := by
  have h2 := twoUnit (p:=p) (by omega)
  apply Prod.ext
  · simp [shearTrack,loc,skew]
    field_simp
    ring
  · simp [shearTrack,loc,skew]
    ring

theorem shearTrack_bij (z : ShearChart p) (y : V K) :
    Bijective (fun q => shearTrack z q y) := by
  have hi : Injective (fun q => shearTrack z q y) := by
    rintro ⟨a,b⟩ ⟨x,v⟩ h
    simp only [shearTrack,Prod.mk.injEq,add_right_inj] at h
    obtain rfl := mul_left_cancel₀ z.hc h.2
    have e := h.1
    simp only [add_left_inj,add_right_inj] at e
    rw [mul_left_cancel₀ z.hd e]
  exact ⟨hi,Finite.surjective_of_injective hi⟩

def shearPath (z : ShearChart p) (y : V K) (i : K) (q : V K) : Point K :=
  (shearTrack z q y,i+shearPhase z (shearTrack z q y))

theorem shearPath_zero (z : ShearChart p) (y : V K) (i : K) :
    shearPath z y i 0 = (y,i+shearPhase z y) := by
  rw [shearPath,shearTrack_zero]

theorem shearPath_T (z : ShearChart p) (y : V K) (i : K) (q : V K) :
    shearPath z y i (q+(1,0)) = shearActT z (shearPath z y i q) := by
  simp only [shearPath,shearTrack_T,shearActT,cubeStep,zero_mul,zero_div,add_zero,zero_add,
    sub_eq_iff_eq_add.mp (shearPhase_T z _)]
  congr 1
  abel

theorem shearPath_L (hp : 5 ≤ p) (z : ShearChart p) (y : V K) (i : K) (q : V K) :
    shearPath z y i (q+(0,1)) = shearActL z (shearPath z y i q) := by
  simp only [shearPath,shearTrack_L hp,shearActL,cubeStep,zero_mul,one_mul,add_zero,
    sub_eq_iff_eq_add.mp (shearPhase_L hp z _)]
  congr 1
  abel

def shearFrame (z : ShearChart p) (Y : K → V K) (π : K → K) (t : Point K) : Point K :=
  shearPath z (Y t.2) (π t.2) t.1

theorem shearFrame_inj (z : ShearChart p) (Y : K → V K) (π : K → K) :
    Injective (shearFrame z Y π) ↔ Injective π := by
  constructor
  · intro h i j e
    obtain ⟨q,hq⟩ := (shearTrack_bij z (Y i)).surjective 0
    obtain ⟨r,hr⟩ := (shearTrack_bij z (Y j)).surjective 0
    exact congrArg Prod.snd (h (a₁ := (q,i)) (a₂ := (r,j)) (by
      simp only [shearFrame,shearPath,hq,hr,e]))
  · rintro h ⟨q,i⟩ ⟨r,j⟩ e
    simp only [shearFrame,shearPath,Prod.mk.injEq] at e
    obtain ⟨he,hl⟩ := e
    rw [he] at hl
    obtain rfl := h (add_right_cancel hl)
    rw [(shearTrack_bij z (Y i)).injective he]

theorem shearInduct (P : V K → Prop) (h : P 0)
    (ht : ∀ q, P q → P (q+(1,0))) (hl : ∀ q, P q → P (q+(0,1))) (q : V K) : P q := by
  have hx (n : ℕ) : P (n,0) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact h
    | succ n ih => simpa using ht _ ih
  have hy (n : ℕ) : P (q.1,n) := by
    induction n with
    | zero => simpa using hx q.1.val
    | succ n ih => simpa using hl _ ih
  simpa using hy q.2.val

def shearWeight (a : ShearData p) (y : V K) :=
  shearPhase (shearC a) y - shearPhase (shearS a) y

theorem shearProductAt (hp : 5 ≤ p) (a : ShearData p) (y : V K) (i j : K) (q : V K) :
    op (factor 0 0) (shearPath (shearR a) 0 i q) (shearPath (shearC a) y j q) =
      shearPath (shearS a) y (i+j+shearWeight a y) q := by
  induction q using shearInduct with
  | h =>
    simp [shearPath_zero,shearPhase_zero,op,factor,shearWeight]
    abel
  | ht q ih => rw [shearPath_T,shearPath_T,shearProductT hp,ih,shearPath_T]
  | hl q ih => rw [shearPath_L hp,shearPath_L hp,shearProductL hp,ih,shearPath_L hp]

theorem shearStableAt (hp : 5 ≤ p) (a : ShearData p) (f : FlatMap p)
    (ht : flatStable f (shearFirst a)) (hl : flatStable f (shearSecond a))
    (y : V K) (i j : K) (e : f.val (0,i) = (y,j+shearPhase (shearC a) y)) (q : V K) :
    f.val (shearPath (shearR a) 0 i q) = shearPath (shearC a) y j q := by
  induction q using shearInduct with
  | h => simpa [shearPath_zero,shearPhase_zero] using e
  | ht q ih => rw [shearPath_T,← shearRowT,ht,shearColT,ih,shearPath_T]
  | hl q ih => rw [shearPath_L hp,← shearRowL,hl,shearColL,ih,shearPath_L hp]

end
end GraphMatroidUltimate
