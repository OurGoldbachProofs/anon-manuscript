import PoissonMaster.Schur
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def state (j : ℕ) : Acc := (List.range j).foldl step ⟨true,402334268299,0⟩
def sqRoot (j : ℕ) := if j = 0 then 0 else nr (j*(m-j)*unit^2/(m*m)) 12
def pairCost (j : ℕ) :=
  roundUp (4*scale*(unit*((m-j)*lowM (m-j-1)+(j+1)*lowM j)-sqRoot j*scale*m))
    (m*(4*lowM j*lowM (m-j-1)-scale^2))
def rightCost (j : ℕ) :=
  roundUp (unit*(j+1)*2*(m-j)*scale) (m*(2*(m-j)*lowM (m-j-1)+j*scale))

theorem state_succ (j : ℕ) : state (j+1) = step (state j) j := by
  simp only [state, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem correct (j : ℕ) (hj : j ≤ 1024) : (state j).ok = true := by
  induction hj using Nat.decreasingInduction with
  | self => exact grid.1
  | of_succ j _ h =>
    rw [state_succ] at h
    simp only [step, Bool.and_eq_true] at h
    exact h.1.1

structure Valid (j : ℕ) : Prop where
  left : 100*scale < 47*lowM j
  right : 100*scale < 47*lowM (m-j-1)
  root : sqRoot j*sqRoot j ≤ j*(m-j)*unit^2/(m*m)
  debit : (state (j+1)).rest + pairCost j = (state j).rest
  credit : (state (j+1)).tail = (state j).tail + rightCost j
  front : ((state j).rest+(state (j+1)).tail)*m*scale < lowD j*unit*(m-j-1)^2
  back : if 4*j < m then 47*scale < 200*lowD (m-j-1)
    else (state (j+1)).tail*m*scale < lowD (m-j-1)*unit*j^2

theorem valid (j : ℕ) (hj : j < 1024) : Valid j := by
  have h := correct (j+1) hj
  rw [state_succ] at h
  simp only [step, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hk, hl, hz, hp, hf⟩, hb⟩ := h
  constructor
  · exact hk
  · exact hl
  · exact hz
  · rw [state_succ]
    exact Nat.sub_add_cancel hp
  · rw [state_succ]; rfl
  · rw [state_succ]; exact hf
  · rw [state_succ]
    split at hb
    · rename_i hh; rw [ite_eq_left hh]; exact of_decide_eq_true hb
    · rename_i hh; rw [ite_eq_right hh]; exact of_decide_eq_true hb

theorem rounded (x y : ℕ) (hy : 0 < y) : x ≤ roundUp x y * y := by
  have h := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
  rw [Nat.succ_mul] at h
  unfold roundUp
  omega

def edge (j : ℕ) : ℝ := j/2048
def kval (j : ℕ) : ℝ := lowM j / (scale : ℝ)
def dval (j : ℕ) : ℝ := lowD j / (scale : ℝ)
def eval (x : ℝ) := (-40+26*x+274*x^2)/1000
def D (x : ℝ) := 879/400-2+x*eval x
def mult (x : ℝ) := 879/400-(1-x)*eval x
def price (j : ℕ) : ℝ := (j : ℝ)/(2048*(unit : ℝ))

theorem eval_mono : MonotoneOn eval (Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  unfold eval
  nlinarith only [hab, sq_le_sq₀ ha (ha.trans hab) |>.mpr hab]

theorem edge_pos (j : ℕ) : 0 ≤ edge j := by unfold edge; positivity
theorem next_edge (j : ℕ) : edge (j+1) = edge j + 1/2048 := by
  unfold edge; push_cast; ring

theorem reflect {j : ℕ} (hj : j < 1024) :
    edge (m-j-1) = 1-edge (j+1) ∧ edge (m-j-1+1) = 1-edge j := by
  unfold edge m
  rw [Nat.cast_add (2048-j-1), Nat.cast_sub (by omega : 1 ≤ 2048-j), Nat.cast_sub (by omega : j ≤ 2048)]
  push_cast
  constructor <;> ring

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale,m]

theorem klower {j : ℕ} (hj : j < 2048) (x : ℝ) (ha : edge j ≤ x)
    (hb : x ≤ edge (j+1)) : kval j ≤ mult x := by
  have hx := (edge_pos j).trans ha
  have he := eval_mono hx (edge_pos (j+1)) hb
  have hb' : edge (j+1) ≤ 1 := by
    unfold edge
    have : (j:ℝ) + 1 ≤ 2048 := by exact_mod_cast hj
    push_cast
    linarith
  have hmul := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (hb.trans hb'))
  have hv : posPart (j+1) ≤ 3000*m*m := by
    unfold posPart
    have h : j+1 ≤ m := hj
    calc
      _ ≤ 260*m*m+2740*m*m := by gcongr
      _ = _ := by ring
  have hsub (v : ℕ) (h : v ≤ m) : v * posPart (j+1) ≤ 21975*m^3+v*negPart := by
    apply le_trans (Nat.mul_le_mul h hv)
    exact le_trans (by norm_num [m] : m*(3000*m*m) ≤ 21975*m^3) (Nat.le_add_right ..)
  have hid : eval (edge (j+1)) = ((posPart (j+1) : ℝ)-negPart)/(10000*2048^2) := by
    unfold eval edge posPart negPart m; push_cast; ring
  unfold kval lowM mult
  dsimp only
  split
  · rename_i h
    have hs : 0 ≤ eval (edge (j+1)) := by
      rw [hid]; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num)
    rw [Nat.cast_sub (hsub _ (Nat.sub_le ..))]
    have hp := mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) hs
    apply le_trans _ (sub_le_sub_left (hmul.trans hp) _)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show j ≤ m by exact Nat.le_of_lt hj)]
    unfold scale posPart negPart m edge eval
    push_cast
    exact le_of_eq (by ring)
  · rename_i h
    have hs : eval (edge (j+1)) ≤ 0 := by
      rw [hid]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)) (by norm_num)
    rw [Nat.cast_sub (hsub _ ((Nat.sub_le ..).trans (Nat.sub_le ..)))]
    have hp := mul_le_mul_of_nonpos_right (sub_le_sub_left hb 1) hs
    apply le_trans _ (sub_le_sub_left (hmul.trans hp) _)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ m-j by unfold m; omega),
      Nat.cast_sub (show j ≤ m by exact Nat.le_of_lt hj)]
    unfold scale posPart negPart m edge eval
    push_cast
    exact le_of_eq (by ring)

theorem dlower {j : ℕ} (hj : j < 2048) (x : ℝ) (ha : edge j ≤ x)
    (hb : x ≤ edge (j+1)) : dval j ≤ D x - 8/10000 := by
  have hx := (edge_pos j).trans ha
  have he := eval_mono (edge_pos j) hx ha
  have hmul := mul_le_mul_of_nonneg_left he hx
  have hsub (v : ℕ) (h : v ≤ m) : v * negPart ≤ 1967*m^3+v*posPart j := by
    apply le_trans (Nat.mul_le_mul_right _ h)
    exact le_trans (by norm_num [m, negPart] : m*negPart ≤ 1967*m^3) (Nat.le_add_right ..)
  have hid : eval (edge j) = ((posPart j : ℝ)-negPart)/(10000*2048^2) := by
    unfold eval edge posPart negPart m; push_cast; ring
  unfold dval lowD D
  dsimp only
  split
  · rename_i h
    have hs : 0 ≤ eval (edge j) := by
      rw [hid]; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num)
    rw [Nat.cast_sub (hsub _ (le_of_lt hj))]
    have hp := mul_le_mul_of_nonneg_right ha hs
    apply le_trans _ (sub_le_sub (add_le_add le_rfl (hp.trans hmul)) le_rfl)
    unfold scale posPart negPart m edge eval
    push_cast
    exact le_of_eq (by ring)
  · rename_i h
    have hs : eval (edge j) ≤ 0 := by
      rw [hid]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)) (by norm_num)
    rw [Nat.cast_sub (hsub _ hj)]
    have hp := mul_le_mul_of_nonpos_right hb hs
    apply le_trans _ (sub_le_sub (add_le_add le_rfl (hp.trans hmul)) le_rfl)
    unfold scale posPart negPart m edge eval
    push_cast
    exact le_of_eq (by ring)
theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]
theorem kval_pos {j : ℕ} (h : 100*scale < 47*lowM j) : 100/47 < kval j := by
  have c : (100:ℝ)*scale < 47*lowM j := by exact_mod_cast h
  unfold kval
  rw [div_lt_div_iff₀ (by norm_num) scale_pos]
  linarith

theorem cover {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    ∃ j : ℕ, j < 1024 ∧ edge j ≤ x ∧ x ≤ edge (j+1) := by
  by_cases he : x = 1/2
  · exact ⟨1023, by decide, by norm_num [edge, he], by norm_num [edge, he]⟩
  refine ⟨⌊x*2048⌋₊, ?_, ?_, ?_⟩
  · exact (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith [lt_of_le_of_ne hy he])
  · unfold edge; exact (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le (by positivity))
  · unfold edge; push_cast
    exact (le_div_iff₀ (by norm_num)).mpr (Nat.lt_floor_add_one _).le

theorem mult_pos {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : 100/47 < mult x := by
  rcases le_total x (1/2) with h|h
  · obtain ⟨j,hj,ha,hb⟩ := cover hx h
    exact (kval_pos (valid j hj).left).trans_le (klower (by omega) x ha hb)
  · obtain ⟨j,hj,ha,hb⟩ := cover (show 0 ≤ 1-x by linarith) (by linarith)
    have hr := reflect hj
    apply (kval_pos (valid j hj).right).trans_le
    exact klower (by unfold m; omega) x (by linarith [hr.1]) (by linarith [hr.2])

theorem root_bound {j : ℕ} (hj : j < 1024) {x : ℝ} (ha : edge j ≤ x) (hx : x ≤ 1/2) :
    (sqRoot j : ℝ)/unit ≤ Real.sqrt x * Real.sqrt (1-x) := by
  have h := (Nat.le_div_iff_mul_le (by decide : 0 < m*m)).mp (valid j hj).root
  have hc : (sqRoot j : ℝ) * sqRoot j * (m*m:ℕ) ≤ j * ((m-j:ℕ) : ℝ) * unit^2 := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_sub (by unfold m; omega : j ≤ m)] at hc
  have h₁ : ((sqRoot j:ℝ)/unit)^2 ≤ edge j * (1-edge j) := by
    rw [div_pow, div_le_iff₀ (pow_pos unit_pos 2)]
    rw [show (m:ℝ) = 2048 by norm_num [m]] at hc
    unfold edge
    linarith only [hc]
  rw [← Real.sqrt_mul ((edge_pos j).trans ha), Real.le_sqrt (by positivity)
    (mul_nonneg ((edge_pos j).trans ha) (by linarith))]
  exact h₁.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-x-edge j by linarith)])

theorem pair_round {j : ℕ} (hj : j < 1024) :
    ((1-edge j)*kval (m-j-1)+edge (j+1)*kval j-(sqRoot j : ℝ)/unit) /
      (kval j * kval (m-j-1) - 1/4) ≤ (pairCost j:ℝ)/unit := by
  have h := valid j hj
  have hk := kval_pos h.left
  have hl := kval_pos h.right
  have hkl : 0 < kval j * kval (m-j-1) - 1/4 := by
    nlinarith only [hk, hl, mul_pos (sub_pos.mpr hk) (sub_pos.mpr hl)]
  have ht : scale^2 < 4*lowM j * lowM (m-j-1) := by
    have h₁ : scale < lowM j := by have := h.left; omega
    have h₂ : scale < lowM (m-j-1) := by have := h.right; omega
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega : scale < 4*lowM j) h₂
  have hr := rounded (4*scale*(unit*((m-j)*lowM (m-j-1)+(j+1)*lowM j)-sqRoot j*scale*m))
    (m*(4*lowM j*lowM (m-j-1)-scale^2)) (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt ht))
  have ht' : 4*scale*(unit*((m-j)*lowM (m-j-1)+(j+1)*lowM j)) ≤
      pairCost j * (m*(4*lowM j*lowM (m-j-1)-scale^2))+4*scale*(sqRoot j*scale*m) := by
    conv_lhs at hr => rw [Nat.mul_sub]
    unfold pairCost
    omega
  have hc := Nat.cast_le (α := ℝ) |>.mpr ht'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ht.le,
    Nat.cast_sub (by unfold m; omega : j ≤ m)] at hc
  rw [show (m:ℝ) = 2048 by norm_num [m]] at hc
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hc
  rw [div_le_div_iff₀ hkl unit_pos]
  unfold edge kval
  push_cast
  have := scale_pos
  have := unit_pos
  field_simp
  linarith only [hc]

theorem right_round {j : ℕ} (hj : j < 1024) :
    edge (j+1) / (kval (m-j-1) + edge j/(2*(1-edge j))) ≤ (rightCost j:ℝ)/unit := by
  have h := valid j hj
  have hl := kval_pos h.right
  have hj' : (j:ℝ) < 1024 := by exact_mod_cast hj
  have hs : 0 < 1-edge j := by unfold edge; linarith
  have hp : 0 < 2*(m-j)*lowM (m-j-1)+j*scale :=
    Nat.add_pos_left (Nat.mul_pos (by unfold m; omega) (by have := h.right; omega)) _
  have h₁ : unit*(j+1)*2*(m-j)*scale ≤ rightCost j * (m*(2*(m-j)*lowM (m-j-1)+j*scale)) :=
    rounded _ _ (Nat.mul_pos (by decide) hp)
  have hc := Nat.cast_le (α := ℝ) |>.mpr h₁
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by unfold m; omega : j ≤ m)] at hc
  rw [show (m:ℝ) = 2048 by norm_num [m]] at hc
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hc
  have h₂ : 0 < kval (m-j-1) + edge j/(2*(1-edge j)) :=
    add_pos_of_pos_of_nonneg (by linarith) (div_nonneg (edge_pos j) (by positivity))
  rw [div_le_div_iff₀ h₂ unit_pos]
  unfold edge kval
  push_cast
  have := scale_pos
  have hh : 0 < 2048-(j:ℝ) := by linarith
  rw [show (1:ℝ)-j/2048 = (2048-j)/2048 by ring]
  field_simp
  linarith only [hc]

theorem front_price {j : ℕ} (hj : j < 1024) :
    price (state j).rest + price (state (j+1)).tail <
      dval j*(1-edge (j+1))^2 := by
  have hc := Nat.cast_lt (α := ℝ) |>.mpr (valid j hj).front
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by unfold m; omega : 1 ≤ m-j),
    Nat.cast_sub (by unfold m; omega : j ≤ m)] at hc
  rw [show (m:ℝ) = 2048 by norm_num [m]] at hc
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hc
  unfold price dval edge
  push_cast
  have hs := scale_pos
  have hu := unit_pos
  field_simp
  linarith only [hc]

theorem back_price {j : ℕ} (hj : j < 1024) :
    47/200 < dval (m-j-1) ∨ price (state (j+1)).tail < dval (m-j-1)*(edge j)^2 := by
  have hb := (valid j hj).back
  split at hb
  · left
    have hc := Nat.cast_lt (α := ℝ) |>.mpr hb
    push_cast at hc
    unfold dval
    rw [div_lt_div_iff₀ (by norm_num) scale_pos]
    linarith
  · right
    have hc := Nat.cast_lt (α := ℝ) |>.mpr hb
    simp only [Nat.cast_mul,Nat.cast_pow] at hc
    rw [show (m:ℝ) = 2048 by norm_num [m]] at hc
    unfold price dval edge
    have hs := scale_pos
    have hu := unit_pos
    field_simp
    linarith only [hc]

end PoissonMaster.Schur
