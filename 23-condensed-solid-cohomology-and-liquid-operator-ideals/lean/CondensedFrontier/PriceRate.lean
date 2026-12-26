import CondensedFrontier.PriceTop
import CondensedFrontier.PriceCoupled

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {L N : ℝ}

def rate (u : I → ℝ) (s : Finset I) := C*credit u s/root (mass u s)
def limit (u : I → ℝ) (s : Finset I) (v : J → ℝ) (t : Finset J) := C*credit u s*credit v t

lemma height_credit (hs : 0 < total u s) (p : Finset I) :
    potential (height u s p) * credit u s = credit u p := by
  rw [credit,credit,show potential (height u s p)*potential (total u s) =
      potential (height u s p*total u s) by
        unfold potential
        rw [root_mul (height_nn ..) hs.le,mul_pow],height,div_mul_cancel₀ _ hs.ne']

lemma rate_gt (hu : ∀ i, 0 ≤ u i) (hs : 0 < mass u s) : 0 < rate u s :=
  div_pos (mul_pos C_pos (pow_pos (root_pos (total_pos hu hs)) _)) (root_pos hs)

lemma limit_gt (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 < mass u s)
    (ht : 0 < mass v t) : 0 < limit u s v t :=
  mul_pos (mul_pos C_pos (pow_pos (root_pos (total_pos hu hs)) _))
    (pow_pos (root_pos (total_pos hv ht)) _)

lemma cost_rate (hu : 0 < total u s) (hv : 0 < total v t) (hs : 0 < mass u s)
    (l : Finset J) :
    cost v t (rate u s) l * limit u s v t = root (mass u s) * pay v l := by
  have hc : 0 < credit u s := pow_pos (root_pos hu) _
  have hd : 0 < credit v t := pow_pos (root_pos hv) _
  have hp := root_pos hs
  have := C_pos
  unfold cost rate limit
  field_simp

lemma mass_scale (hl : 0 < L) (hu : 0 < total u s) (hs : 0 < mass u s) (p : Finset I) :
    load u s L p / load u s L s = mass u p / mass u s := by
  unfold load
  field_simp

lemma load_root (hu : ∀ i, 0 ≤ u i) (hs : 0 < mass u s) (hl : 0 < L) (p : Finset I) :
    root (load u s L p / load u s L s) * root (mass u s) = root (mass u p) := by
  rw [mass_scale hl (total_pos hu hs) hs,← root_mul (div_nonneg (mass_nn hu _) hs.le) hs.le,
    div_mul_cancel₀ _ hs.ne']

lemma den_pos (hu : ∀ i, 0 ≤ u i) (hs : 0 < mass u s) :
    0 < density u s := div_pos hs (sq_pos_of_pos (total_pos hu hs))

lemma balance (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t) :
    load u s (rate v t) s*density v t=(1-delta)*density u s := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  rw [load,rate,div_pow,mul_pow,C_cube,root_cube ht.le,credit,potential_cube hq.le]
  unfold density
  field_simp

lemma limit_cube (hu : 0 ≤ total u s) (hv : 0 ≤ total v t) :
    limit u s v t ^ 3 = 27/16*(1-delta)*(total u s)^2*(total v t)^2 := by
  rw [limit,mul_pow,mul_pow,C_cube,credit,credit,potential_cube hu,potential_cube hv]

variable [DecidableEq I] [DecidableEq J]

lemma axis_defects (hu : Axis u s (rate v t)) (hv : Axis v t (rate u s)) :
    let X := load u s (rate v t) s
    let Y := load v t (rate u s) t
    1-X+(1-Y) ≤ 21/100000 ∧ 7*density u s ≤ 1522/10000 ∧
      (1-delta)*density v t ≤ density u s := by
  have h₁ := balance hu.nn hv.nn hu.pos hv.pos
  have h₂ := balance hv.nn hu.nn hv.pos hu.pos
  have hx := (CondensedDeepExt.Price.ratio_constraints hu.nn hu.pos hu.rate hu.expensive).2
  have hy := (CondensedDeepExt.Price.ratio_constraints hv.nn hv.pos hv.rate hv.expensive).2
  let X := load u s (rate v t) s
  let Y := load v t (rate u s) t
  let U := density u s
  let V := density v t
  have hU : 0 < U := den_pos hu.nn hu.pos
  have hV : 0 < V := den_pos hv.nn hv.pos
  change X+2/9*U^2 ≤ 1 at hx
  change Y+2/9*V^2 ≤ 1 at hy
  change X*V = (1-delta)*U at h₁
  change Y*U = (1-delta)*V at h₂
  have hn : 0 < 1-delta := by norm_num [delta]
  have h₃ : X*Y = (1-delta)^2 := by
    apply mul_right_cancel₀ (mul_pos hU hV).ne'
    linarith only [congrArg₂ (· * ·) h₁ h₂]
  have hp : 2*(1-delta) ≤ X+Y := by
    have hx' : 0 < X := pos_of_mul_pos_left (h₁.symm ▸ mul_pos hn hU : 0 < X*V) hV.le
    have hy' : 0 < Y := pos_of_mul_pos_left (h₂.symm ▸ mul_pos hn hV : 0 < Y*U) hU.le
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [sq_nonneg (X-Y),h₃]
  have hl : (1-delta)*U ≤ V := h₁.symm.le.trans
    (mul_le_of_le_one_left hV.le (by linarith only [hx,sq_nonneg U]))
  change 1-X+(1-Y) ≤ 21/100000 ∧ 7*U ≤ 1522/10000 ∧ (1-delta)*V ≤ U
  refine ⟨by unfold delta at hp; linarith only [hp],?_,
    h₂.symm.le.trans (mul_le_of_le_one_left hU.le (by linarith only [hy,sq_nonneg V]))⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  have hm := pow_le_pow_left₀ (mul_pos hn hU).le hl 2
  unfold delta at hp hm
  linarith only [hm,hp,hx,hy,sq_nonneg U]

lemma buy (hu : Axis u s L) (hd : 1-load u s L s ≤ 21/100000)
    (hb : 7*density u s ≤ 1522/10000) :
    ∃ (k : ℕ) (p : Finset I) (a b m H t R : ℝ), 0 < k ∧ p ⊆ s ∧ p.card = 7*k ∧
      Band a b m H t R ∧ R ≤ mass u p / mass u s ∧
      7*k*m^2*(mass u s)^2 ≤ (total u s)^2*mass u p := by
  have h₀ := den_pos hu.nn hu.pos
  let k := ⌈7/100/(7*density u s)⌉₊
  have hle : 7/100 ≤ (↑(7*k):ℝ)*density u s := by
    have he := (div_le_iff₀ (show 0 < 7*density u s by positivity)).mp (Nat.le_ceil (7/100/(7*density u s)))
    push_cast
    change 7/100 ≤ (k:ℝ)*(7*density u s) at he
    linarith only [he]
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hr : (↑(7*k):ℝ)*density u s ≤ 1522/10000 := by
    by_cases he : k = 1
    · simpa [he] using hb
    have hn : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hlt : (k:ℝ) < 7/100/(7*density u s)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hlt
    push_cast
    linarith only [hlt,mul_le_mul_of_nonneg_right hn h₀.le]
  have hp := hu.pos
  have hw := hu.length
  have hn : 7*k ≤ s.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hp
    unfold density at hr
    field_simp at hr
    linarith only [CondensedDeepExt.Price.width_mass hu.nn s,hr,sq_nonneg (total u s)]
  obtain ⟨m,H,t,R,a,b,hl,hh,B,hf⟩ := table hle hr
  obtain ⟨p,hs,hc,hm⟩ := hu.top hd (by omega) hn B hl hh hf
  have hm' := B.density
  have he := pow_le_pow_left₀ (by positivity) hm 2
  have hq := CondensedDeepExt.Price.width_mass hu.nn p
  rw [hc] at hq
  have hz : 0 < (↑(7*k):ℝ) := by positivity
  unfold density height at he
  field_simp at he
  have hmass : (↑(7*k):ℝ)*m^2*mass u s^2 ≤ (total u s)^2*mass u p := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [he,mul_le_mul_of_nonneg_right hq (sq_nonneg (total u s))]
  refine ⟨k,p,a,b,m,H,t,R,hk,hs,hc,B,?_,by push_cast at hmass; exact hmass⟩
  rw [B.portion,le_div_iff₀ hp]
  unfold density at hl
  field_simp at hl
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  linarith only [hmass,mul_le_mul_of_nonneg_right hl (show 0 ≤ m^2*mass u s by positivity)]

end CondensedFrontier.Price
