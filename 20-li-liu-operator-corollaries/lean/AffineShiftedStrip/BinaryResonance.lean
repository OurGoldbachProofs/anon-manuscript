import AffineShiftedStrip.ShortPrime
import AffineShiftedStrip.LocalPrimes

namespace AffineShiftedStrip.Binary
open Finset Polynomial Singular Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def powerBase (B P : RingPoly) := P.Monic ∧ Prime P ∧ ∃ j : ℕ, 0 < j ∧ B = P^j

def mangoldt (B : RingPoly) : ℝ :=
  if h : ∃ P, powerBase B P then (h.choose.natDegree:ℝ) else 0

theorem baseValue {P : RingPoly} (hm : P.Monic) (hp : Prime P) {j : ℕ} (hj : 0 < j) :
    mangoldt (P^j) = P.natDegree := by
  have ex : ∃ Q, powerBase (P^j) Q := ⟨P,hm,hp,j,hj,rfl⟩
  rw [mangoldt,dite_eq_left ex]
  obtain ⟨hq,hq',k,_,e⟩ := ex.choose_spec
  have hd : P ∣ ex.choose^k := e ▸ dvd_pow_self P hj.ne'
  have eq := eq_of_monic_of_associated hm hq
    (hp.irreducible.associated_of_dvd hq'.irreducible (hp.dvd_of_dvd_pow hd))
  exact congrArg (fun u : RingPoly => (u.natDegree:ℝ)) eq.symm

def unitsLayer (h : RingPoly) (n : ℕ) :=
  let : Fintype (Monics (ZMod 2) n) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  (univ.image fun x : Monics (ZMod 2) n => x.1).filter (fun A => IsCoprime A h)

theorem layerSpec (h A : RingPoly) (n : ℕ) :
    A ∈ unitsLayer h n ↔ (A.Monic ∧ A.natDegree = n) ∧ IsCoprime A h := by
  let : Fintype (Monics (ZMod 2) n) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  unfold unitsLayer
  rw [mem_filter,mem_image]
  refine and_congr_left' ⟨?_,fun h => ⟨⟨A,h⟩,mem_univ _,rfl⟩⟩
  rintro ⟨x,_,rfl⟩
  exact x.2

def Pmn (h c : RingPoly) (m n : ℕ) :=
  pairCount (unitsLayer h m) (unitsLayer h n) h c mangoldt

theorem exactCounts (h P : RingPoly) (hm : P.Monic) (hp : Prime P) (hn : ¬P ∣ h)
    (hs : 3*P.natDegree < h.natDegree) :
    let g := P.natDegree
    Pmn h P g (2*g) = (g:ℝ)^2 ∧ Pmn h P (2*g) g = 0 ∧ Pmn h 1 g (2*g) = 0 := by
  have co := hp.irreducible.coprime_iff_not_dvd.mpr hn
  refine resonance _ _ _ _ _ hp hm hp.irreducible.natDegree_pos hs
    (fun A hA => ((layerSpec _ _ _).mp hA).1) (fun B hB => ((layerSpec _ _ _).mp hB).1)
    ((layerSpec _ _ _).mpr ⟨⟨hm,rfl⟩,co⟩)
    ((layerSpec _ _ _).mpr ⟨⟨hm.pow _,natDegree_pow _ _⟩,co.pow_left⟩) ?_ ?_
    (baseValue hm hp (by decide : 0 < 2))
  · intro B _ hb
    unfold mangoldt at hb
    split at hb
    next h =>
      obtain ⟨Q,hq,hq',j,_,hj⟩ := h
      exact ⟨Q,hq',hq,j,hj⟩
    contradiction
  simpa using baseValue hm hp (by decide : 0 < 1)

def bEntry (h P : RingPoly) (a : ℝ) :=
  let g := P.natDegree
  strip 2 a h.natDegree g (2*g) *
    ((Pmn h 1 g (2*g) - (Pmn h P g (2*g)+Pmn h P (2*g) g)/2) *
      (2:ℝ)^(-((g:ℝ)+2*g)/2))

theorem entryLower (h P : RingPoly) (hm : P.Monic) (hp : Prime P) (hn : ¬P ∣ h)
    (hs : 3*P.natDegree < h.natDegree) (a : ℝ) (ha : a ≤ 1/2) :
    (P.natDegree:ℝ)^2/4 * (2:ℝ)^(2*a*h.natDegree-(3*a+3/2)*P.natDegree) ≤
      |bEntry h P a| := by
  obtain ⟨h₁,h₂,h₃⟩ := exactCounts h P hm hp hn hs
  unfold bEntry
  dsimp only
  rw [h₁,h₂,h₃]
  exact operatorB _ _ _ ha (by positivity)

theorem uniformFailure (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) (M : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ h : RingPoly, h.natDegree = d →
      ∃ P : RingPoly, P.Monic ∧ Prime P ∧ ¬P ∣ h ∧
        (∀ q : RingPoly, q.Monic → Prime q → ¬q ∣ h → P.natDegree ≤ q.natDegree) ∧
        M < |bEntry h P a| := by
  let g := fun d : ℕ => (Nat.log 2 d:ℝ)+1
  have g0 : ∀ d, 1 ≤ g d := by intro d; unfold g; simp
  have hg := degreeSmall g g0 (fun _ => le_rfl)
  have hs := (allModuli a ha g g0 (fun _ => le_rfl)).1
  have ht : Tendsto (fun d : ℕ => 1/4 * (2:ℝ)^(a*d)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
        (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop))
  filter_upwards [hs, (hg.const_mul_left (3*a+3/2)).def ha, ht.eventually (eventually_gt_atTop M),
    eventually_ge_atTop 1] with d hd he ht' hd1
  intro h hh
  have hn : h ≠ 0 := by intro e; rw [e,natDegree_zero] at hh; omega
  obtain ⟨P,hm,hp,nh,hg',small⟩ := minimalDegree h hn
  refine ⟨P,hm,hp,nh,small,?_⟩
  rw [hh] at hg'
  have hl : (P.natDegree:ℝ) ≤ g d := by unfold g; exact_mod_cast hg'
  have h1 : (1:ℝ) ≤ P.natDegree := by exact_mod_cast hp.irreducible.natDegree_pos
  have hs' : 3*P.natDegree < h.natDegree := by
    rw [hh]; exact_mod_cast (show 3*(P.natDegree:ℝ) < d by linarith)
  apply lt_of_lt_of_le ht'
  refine le_trans ?_ (entryLower h P hm hp nh hs' a hb)
  rw [hh]
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg d)] at he
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · nlinarith
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [le_trans (le_abs_self _) he,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*a+3/2 by positivity)])

end
end AffineShiftedStrip.Binary
