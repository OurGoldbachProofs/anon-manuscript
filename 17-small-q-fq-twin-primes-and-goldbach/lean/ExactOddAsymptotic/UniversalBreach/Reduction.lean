import ExactOddAsymptotic.UniversalBreach.Peeling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.UniversalBreach

abbrev ErrorTable := ℝ → ℕ → ℝ

def SmallRough (P : ℝ → ℕ → Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ k : ℝ, 0 < k → k < d → ∃ N : ℕ, ∀ n ≥ N, P k n

def Star (f : ErrorTable) : Prop :=
  ∀ ε : ℝ, 0 < ε → SmallRough (fun k n => |f k n| < ε)

theorem small_both {P Q : ℝ → ℕ → Prop} (p : SmallRough P) (q : SmallRough Q) :
    SmallRough (fun k n => P k n ∧ Q k n) := by
  obtain ⟨a,ha,pa⟩ := p
  obtain ⟨b,hb,pb⟩ := q
  refine ⟨min a b,lt_min ha hb,fun k hk h => ?_⟩
  obtain ⟨i,hi⟩ := pa k hk (lt_min_iff.mp h).1
  obtain ⟨j,hj⟩ := pb k hk (lt_min_iff.mp h).2
  exact ⟨max i j,fun n hn => ⟨hi n (max_le_iff.mp hn).1,hj n (max_le_iff.mp hn).2⟩⟩

theorem small_map {P Q : ℝ → ℕ → Prop} (hp : SmallRough P)
    (h : ∀ k n, P k n → Q k n) : SmallRough Q := by
  obtain ⟨d,hd,g⟩ := hp
  refine ⟨d,hd,fun k hk hkd => ?_⟩
  obtain ⟨N,hN⟩ := g k hk hkd
  exact ⟨N,fun n hn => h k n (hN n hn)⟩

theorem star_add {f g : ErrorTable} (hf : Star f) (hg : Star g) :
    Star (fun k n => f k n + g k n) := by
  intro ε he
  apply small_map (small_both (hf (ε/2) (half_pos he)) (hg (ε/2) (half_pos he)))
  rintro k n ⟨a,b⟩
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

theorem star_compare {f g : ErrorTable} (hg : Star g)
    (h : SmallRough (fun k n => |f k n| ≤ g k n)) : Star f := by
  intro ε he
  apply small_map (small_both h (hg ε he))
  exact fun k n p => lt_of_le_of_lt (p.1.trans (le_abs_self _)) p.2

def Power (q : ℝ) (r : ℚ) (f : ErrorTable) : Prop :=
  ∀ η : ℚ, 0 < η → SmallRough (fun k n => |f k n| ≤ (q ^ ((r+η : ℚ) : ℝ)) ^ n)

theorem power_star {q : ℝ} {r : ℚ} {f : ErrorTable} (hq : 1 < q)
    (hr : r < 0) (hf : Power q r f) : Star f := by
  intro ε he
  let η := -r/2
  have hη : 0 < η := by unfold η; linarith
  have hn : ((r+η : ℚ) : ℝ) < 0 := by
    exact_mod_cast (show r+η<0 by unfold η; linarith)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (show 0 ≤ q by linarith) _) (Real.rpow_lt_one_of_one_lt_of_neg hq hn)
  obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp (ht.eventually (eventually_lt_nhds he))
  obtain ⟨d,hd,g⟩ := hf η hη
  refine ⟨d,hd,fun k hk hkd => ?_⟩
  obtain ⟨i,hi⟩ := g k hk hkd
  exact ⟨max i j,fun n h => lt_of_le_of_lt (hi n (max_le_iff.mp h).1)
    (hj n (max_le_iff.mp h).2)⟩

theorem star_square {f g : ErrorTable} (hg : Star g)
    (h : SmallRough (fun k n => (f k n)^2 ≤ g k n)) : Star f := by
  intro ε he
  apply small_map (small_both h (hg (ε^2) (pow_pos he 2)))
  intro k n p
  apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
  rw [sq_abs]
  exact lt_of_le_of_lt (p.1.trans (le_abs_self _)) p.2

structure BoxBounds (q : ℝ) (d z g : ℚ)
    (D main flat tail repeated distinct : ErrorTable) : Prop where
  split : SmallRough (fun k n => |D k n| ≤ flat k n + tail k n + |main k n|)
  sieve : Star tail
  exceptional : Star flat
  dispersion : SmallRough (fun k n => (main k n)^2 ≤ repeated k n + distinct k n)
  diagonal : Power q (3*d+z-2+2*g) repeated
  completion : Power q (2*d-1-z/2+g) distinct

theorem three_box_closure {q : ℝ} {u v z g : ℚ}
    {D main flat tail repeated distinct : ErrorTable}
    (hq : 1 < q) (lo : (u+v)/3 ≤ z) (hi : z ≤ (1-v)/2)
    (hg : 6*g<u+13*v-6)
    (b : BoxBounds q (1-v) z g D main flat tail repeated distinct) : Star D := by
  obtain ⟨hr,hd⟩ := kl_window lo hi hg
  have hm := star_square (star_add (power_star hq hr b.diagonal)
    (power_star hq hd b.completion)) b.dispersion
  have hm' : Star (fun k n => |main k n|) := by
    intro ε he
    simp only [abs_abs]
    exact hm ε he
  exact star_compare (star_add (star_add b.exceptional b.sieve) hm') b.split

structure SieveBounds (q : ℝ) (u v y z a : ℚ)
    (D tail short middle long : ErrorTable) : Prop where
  split : SmallRough (fun k n => |D k n| ≤ tail k n + short k n + middle k n + |long k n|)
  model : Star tail
  smooth : Power q ((3-v-3*u-4*(1-u-y))/4) short
  spectral : Power q ((3*z-u-v)/4) middle
  fourth : Power q (cost a (1-u-v) (1-u)-tau a (1-u-v) (1-v) 0)
    (fun k n => ((long k n)^2)^2)

theorem signed_closure {q : ℝ} {u v y z a : ℚ} (hq : 1<q) (h : Breach u v)
    {D tail short middle long : ErrorTable}
    (hs : 4*y<1+v-u) (hz : 3*z<u+v)
    (ha : (1-u)/2 ≤ a) (hb : a < u+v-1/2)
    (s : SieveBounds q u v y z a D tail short middle long) : Star D := by
  have h₁ := power_star hq (by linarith : (3-v-3*u-4*(1-u-y))/4 < 0) s.smooth
  have h₂ := power_star hq (by linarith : (3*z-u-v)/4 < 0) s.spectral
  have cap : cost a (1-u-v) (1-u) < tau a (1-u-v) (1-v) 0 := by
    have hw := h.1.2.2.2
    have hv := h.1.2.1
    have hu := h.1.1
    have hc : 0 ≤ cost a (1-u-v) (1-u) := by unfold cost; linarith
    rw [reflection_gap hc]
    exact ⟨by linarith,by linarith [h.2.2],by linarith⟩
  have h₃ := power_star hq (sub_neg.mpr cap) s.fourth
  have h₄ : Star (fun k n => (long k n)^2) :=
    star_square h₃ ⟨1,one_pos,fun _ _ _ => ⟨0,fun _ _ => le_rfl⟩⟩
  have h₅ : Star long := star_square h₄ ⟨1,one_pos,fun _ _ _ => ⟨0,fun _ _ => le_rfl⟩⟩
  have h₆ : Star (fun k n => |long k n|) := by
    intro ε he
    simp only [abs_abs]
    exact h₅ ε he
  exact star_compare (star_add (star_add (star_add s.model h₁) h₂) h₆) s.split

end ExactOddAsymptotic.UniversalBreach
