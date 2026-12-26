import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
namespace NonunitNorm
open OddHilbert

theorem normalizeDifference {K : Type*} [CommRing K] (a x y u v α : K) :
    (x - α*y)*(u - a*v) - (u - α*v)*(x - a*y) = (x*v-y*u)*(α-a) := by
  ring

/-- Changing j to -j changes the weighted logarithm's sign.
The other computation uses 1-z⁻¹ = -z⁻¹(1-z). -/
theorem inverseCorrection {K : Type*} [Field K] (E D t : K)
    (hinv : D = -E) (hprod : D = E+t) : t = -2*E := by
  linear_combination hinv - hprod

def correction (p h z : ℕ) : List ℕ := [0, h*z%p, 2*h*z%p]

def excluded (a p h : ℕ) (e : Entry) (scores : List ℕ) : Prop :=
  e.q.Prime ∧ a = 1 + 2^h ∧ e.t^p % e.q = a % e.q ∧
    (∀ u : ℕ, u^p % e.q = a % e.q → u % e.q = e.t) ∧
    (∀ m, fieldLog p e m ↔ m = e.E) ∧
    ∃ t : Entry, t.q = 2 ∧ t.t = 1 ∧ (∀ z, fieldLog p t z ↔ z = t.E) ∧
      ∀ z m, fieldLog p t z → fieldLog p e m →
        ∀ c ∈ correction p h z, (m+c)%p ∉ scores

theorem avoid {a p h : ℕ} {e t : Entry} {scores : List ℕ}
    (hp : p.Prime) (hq : e.q.Prime) (ha : a = 1 + 2^h)
    (h₂ : t.q = 2) (ht : t.t = 1) (hc : p.Coprime (e.q-1))
    (hi : indicesOK p) (he : valid p a e) (hv : valid p a t)
    (hs : ∀ c ∈ correction p h t.E, (e.E+c)%p ∉ scores) : excluded a p h e scores := by
  have hf := fieldLog_iff hp hi he hq
  have hg := fieldLog_iff hp hi hv (by rw [h₂]; decide)
  refine ⟨hq,ha,he.2.2.2.1,fun _ => leftRoot hp hq he hc,hf,t,h₂,ht,hg,?_⟩
  intro z m hz hm
  rw [(hg z).mp hz,(hf m).mp hm]
  exact hs

theorem base3degree5 : excluded 3 5 1 ⟨23,18,4,1,0⟩ [3] := by
  refine avoid (t := ⟨2,1,4,4,1⟩) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem base3degree7 : excluded 3 7 1 ⟨97,53,2,3,0⟩ [0] := by
  refine avoid (t := ⟨2,1,3,1,1⟩) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem base3degree11 : excluded 3 11 1 ⟨19,15,10,0,0⟩ [4] := by
  refine avoid (t := ⟨2,1,10,8,1⟩) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem base5degree5 : excluded 5 5 2 ⟨23,11,4,1,0⟩ [0] := by
  refine avoid (t := ⟨2,1,4,4,1⟩) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem base5degree7 : excluded 5 7 2 ⟨19,17,6,2,0⟩ [0] := by
  refine avoid (t := ⟨2,1,3,1,1⟩) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem base5degree11 : excluded 5 11 2 ⟨17,6,10,5,0⟩ [6] := by
  refine avoid (t := ⟨2,1,10,8,1⟩) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel


def near : List Entry :=
  [⟨7,5,10,0,0⟩, ⟨311,28,5,2,0⟩, ⟨491,43,10,8,0⟩, ⟨152203,63420,10,8,0⟩]

theorem exceptionalChart :
    norm 11 3 25 12 = (11:ℤ)^4*7*311*491*152203 ∧
    (∀ e ∈ near, 12*e.t % e.q = 25 % e.q) ∧
    ∀ m, fieldWeight 11 near m ↔ m = 7 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have hv : ∀ e ∈ near, valid 11 3 e := by decide +kernel
  have hq : ∀ e ∈ near, e.q.Prime := by
    simp only [near, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl|rfl|rfl|rfl) <;> norm_num
  intro m
  rw [fieldWeight_iff (by decide) (by decide +kernel) hv hq, show weight 11 near = 7 by decide,
    eq_comm]

def first : List Entry :=
  [⟨5,2,5,0,0⟩, ⟨577,569,5,0,0⟩, ⟨2237,2229,5,5,0⟩]

theorem chartFirst :
    norm 11 3 (-8) 1 = -(11:ℤ)^3*5*577*2237 ∧
    (∀ e ∈ first, (e.t+8) % e.q = 0) ∧
    ∀ m, fieldWeight 11 first m ↔ m = 5 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have hv : ∀ e ∈ first, valid 11 3 e := by decide +kernel
  have hq : ∀ e ∈ first, e.q.Prime := by
    simp only [first, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl|rfl|rfl) <;> norm_num
  intro m
  rw [fieldWeight_iff (by decide) (by decide +kernel) hv hq, show weight 11 first = 5 by decide,
    eq_comm]

def second : List Entry :=
  [⟨3,0,5,0,0⟩, ⟨13,9,10,10,0⟩, ⟨41,27,10,5,0⟩, ⟨653,607,5,6,0⟩, ⟨8719,1869,10,7,0⟩]

theorem chartSecond :
    norm 11 3 9 14 = -(11:ℤ)^3*3*13*41*653*8719 ∧
    (∀ e ∈ second, 14*e.t % e.q = 9 % e.q) ∧
    ∀ m, fieldWeight 11 second m ↔ m = 6 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have hv : ∀ e ∈ second, valid 11 3 e := by decide +kernel
  have hq : ∀ e ∈ second, e.q.Prime := by
    simp only [second, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl|rfl|rfl|rfl|rfl) <;> norm_num
  intro m
  rw [fieldWeight_iff (by decide) (by decide +kernel) hv hq, show weight 11 second = 6 by decide,
    eq_comm]

theorem splitWeights (T : ℤ) :
    -T+(T+4)-3 = 1 ∧ 3*(-T)+3*(T+4)+4*(-3) = 0 ∧
    3*(-T)+4*(T+4)+9*(-3) = T-11 ∧
    10*(-T)+6*(T+4)+7*(-3) = 3-4*T := by
  omega

#print axioms chartFirst
#print axioms chartSecond
#print axioms splitWeights
#print axioms normalizeDifference
#print axioms inverseCorrection
#print axioms avoid
#print axioms base3degree5
#print axioms base3degree7
#print axioms base3degree11
#print axioms base5degree5
#print axioms base5degree7
#print axioms base5degree11
#print axioms exceptionalChart
end NonunitNorm
