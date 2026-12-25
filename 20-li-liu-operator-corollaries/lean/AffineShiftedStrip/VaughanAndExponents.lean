import Mathlib

/-! The convolution identities only need the ring laws, inversion and an
additive coefficient map. The maximum statements include an attaining point. -/
namespace AffineShiftedStrip
open Set
set_option maxHeartbeats 900000
noncomputable section

section Convolution
variable {A B : Type*} [CommRing A] [AddCommGroup B]

theorem vaughanLambda (ms ml R ls ll : A) (inv : (ms + ml) * R = 1)
    (coeff : A →+ B) (short : coeff ls = 0) :
    coeff (ls + ll) =
      coeff (ms * (R * (ls + ll)) - ms * R * ls + ml * R * ll) := by
  have h : ms * (R * (ls + ll)) - ms * R * ls + ml * R * ll =
      (ms + ml) * R * ll := by ring
  rw [h, inv, one_mul, map_add, short, zero_add]

theorem vaughanMobius (ms ml R : A) (inv : (ms + ml) * R = 1) :
    ms + ml = 2 * ms - ms * ms * R + ml * ml * R := by
  linear_combination (ms - ml) * inv

end Convolution

def beta (z : ℝ) := max (1/2) (min 1 (3/4 + z/4))

/-- Logarithmic exponents of the two conductor estimates, before taking
the square root. The sum inside the second estimate costs a maximum. -/
def layerExponent (z t : ℝ) := min (2-t) (max (1-t) (1+z+t))

theorem sieveOptimization (z : ℝ) :
    IsGreatest (layerExponent z '' Ici 0) (2 * beta z) := by
  constructor
  · by_cases h : 1 ≤ z
    · exact ⟨0, mem_Ici.mpr le_rfl, by unfold beta layerExponent; simp only [min_def, max_def]; split_ifs <;> linarith⟩
    by_cases l : z ≤ -1
    · exact ⟨0, mem_Ici.mpr le_rfl, by unfold beta layerExponent; simp only [min_def, max_def]; split_ifs <;> linarith⟩
    exact ⟨(1-z)/2, by simp only [mem_Ici]; linarith, by unfold beta layerExponent; simp only [min_def, max_def]; split_ifs <;> linarith⟩
  · rintro _ ⟨t, ht, rfl⟩
    change 0 ≤ t at ht
    unfold layerExponent beta
    simp only [min_def, max_def]
    split_ifs <;> linarith

def corner (a u x : ℝ) := min (-1/2+x/2) (beta (x-u)) - a*x
def vertex (u : ℝ) := if u ≤ 2 then 3 else if u ≤ 3 then 5-u else 2
def peak (a u : ℝ) :=
  if u ≤ 2 then 1-3*a else if u ≤ 3 then (4-u)/2-a*(5-u) else 1/2-2*a

theorem betaSlope {s t : ℝ} (h : s ≤ t) :
    beta t ≤ beta s + (t-s)/4 := by
  unfold beta
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem cornerRight {a x y u : ℝ} (ha : 1/4 < a) (h : y ≤ x) :
    corner a u x ≤ beta (y-u) - a*y := by
  unfold corner
  linarith only [min_le_right (-1/2+x/2) (beta (x-u)),
    betaSlope (show y-u ≤ x-u by linarith), mul_nonneg
      (sub_nonneg.mpr ha.le) (sub_nonneg.mpr h)]

theorem intersection (u : ℝ) :
    -1/2 + vertex u / 2 = beta (vertex u - u) := by
  unfold vertex beta
  split_ifs <;> grind

theorem cornerMaximum (a u : ℝ) (lo : 1/4 < a) (hi : a < 1/2) :
    IsGreatest (range (corner a u)) (peak a u) := by
  have val : peak a u = -1/2 + vertex u / 2 - a * vertex u := by
    unfold peak vertex
    split_ifs <;> ring
  rw [val]
  constructor
  · exact ⟨vertex u, by unfold corner; rw [← intersection, min_self]⟩
  · rintro _ ⟨x, rfl⟩
    rcases le_total x (vertex u) with h|h
    · unfold corner
      linarith only [min_le_left (-1/2+x/2) (beta (x-u)),
        mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr h)]
    rw [intersection]
    exact cornerRight lo h

theorem compressedDecay (a u x : ℝ) (lo : 1/4 < a) (hi : a < 1/2) (hu : 3 ≤ u) :
    corner a u x ≤ 1/2-2*a ∧ 1/2-2*a < 0 := by
  have hh := (cornerMaximum a u lo hi).2 (mem_range_self x)
  have h : peak a u = 1/2-2*a := by
    rcases hu.eq_or_lt with e|e
    · subst u; norm_num [peak]; ring
    simp [peak, show ¬ u ≤ 2 by linarith, not_le.mpr e]
  exact ⟨hh.trans_eq h, by linarith⟩

/-- The extra domain restriction x ≥ u excludes the unconstrained
critical point as soon as u > 5/2. -/
theorem constrainedMaximum (a u : ℝ) (lo : 1/4 < a) (hi : a < 1/2) :
    IsGreatest (corner a u '' Ici u)
      (if u ≤ 5/2 then peak a u else 3/4 - a*u) := by
  split
  next h =>
    have hv : u ≤ vertex u := by unfold vertex; split_ifs <;> linarith
    constructor
    · refine ⟨vertex u, hv, ?_⟩
      unfold corner
      rw [← intersection, min_self]
      unfold peak vertex
      split_ifs <;> ring
    · rintro _ ⟨x, _, rfl⟩
      exact (cornerMaximum a u lo hi).2 (mem_range_self x)
  next h =>
    have e : beta (u-u) = 3/4 := by norm_num [beta]
    constructor
    · exact ⟨u, mem_Ici.mpr le_rfl, by unfold corner; rw [e, min_eq_right (by linarith)]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (cornerRight (u := u) lo (show u ≤ x from hx)).trans_eq (by rw [e])

theorem envelopeMaximum (a b ρ : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    IsGreatest (range fun x : ℝ => min (x/2-ρ) b - a*x) (b-2*a*(b+ρ)) := by
  constructor
  · refine ⟨2*(b+ρ), ?_⟩
    dsimp only
    rw [show 2*(b+ρ)/2-ρ = b by ring, min_self]; ring
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rcases le_total (x/2-ρ) b with h|h
    · rw [min_eq_left h]
      linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
    rw [min_eq_right h]
    linarith only [mul_nonneg ha (sub_nonneg.mpr h)]

theorem originalCorner (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    IsGreatest (range fun x : ℝ => min (-1/2+(1/2-a)*x) (1-a*x)) (1-3*a) := by
  have h := envelopeMaximum a 1 (1/2) ha hb
  have f : (fun x : ℝ => min (x/2-1/2) 1-a*x) =
      (fun x : ℝ => min (-1/2+(1/2-a)*x) (1-a*x)) := by
    funext x; rw [← min_sub_sub_right]; ring_nf
  rwa [f, show 1 - 2*a*(1+1/2) = 1-3*a by ring] at h

def saving (α δ : ℝ) (b : ℕ) := (1/2-α-2*δ)*b/(b+1 : ℝ)

theorem chooseSaving (α ε : ℝ) (ha : α < 1/2) (he : 0 < ε) :
    ∃ δ : ℝ, ∃ b : ℕ, 0 < δ ∧ δ < 1/8 ∧ 8 ≤ b ∧ 0 < saving α δ b ∧
      1/2-α-ε/2 < saving α δ b ∧ 1-2*α-ε < 2*saving α δ b := by
  let δ := min (min (ε/8) ((1/2-α)/4)) (1/16)
  have hd : 0 < δ := by
    unfold δ
    have : 0 < 1/2-α := by linarith
    positivity
  have hδ : δ ≤ ε/8 ∧ δ ≤ (1/2-α)/4 ∧ δ ≤ 1/16 := by unfold δ; grind
  obtain ⟨b,hb⟩ := exists_nat_gt (max 8 ((1/2-α)/(ε/4)))
  obtain ⟨h8,hb'⟩ := max_lt_iff.mp hb
  have hv := (div_lt_iff₀ (by positivity : 0 < ε/4)).mp hb'
  have ht : 1/2-α-ε/2 < saving α δ b := by
    unfold saving
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hv, he, mul_le_mul_of_nonneg_right hδ.1 (Nat.cast_nonneg (α := ℝ) b)]
  refine ⟨δ,b,hd,by linarith,by exact_mod_cast h8.le,?_,ht,by linarith⟩
  unfold saving
  have : 0 < 1/2-α-2*δ := by linarith
  have : (0 : ℝ) < b := by linarith
  positivity

theorem parameterWindows (n r : ℕ) (hr : 9*n ≤ 20*r) (hr' : 20*r ≤ 11*n) (hn : 0 < n)
    (K δ E : ℝ) (hk : 4*E+4 < K*δ) :
    2*(n/8)+2*(n/32)+n/8 < r ∧ 2*r ≤ n+n/10 ∧ n/5 < r ∧
    1/4-K*δ/4 < -E ∧ (1:ℝ)/300 < 1/100 ∧ (1:ℝ)/100 < 1/8/6 := by
  refine ⟨by omega,by omega,by omega,by linarith,by norm_num,by norm_num⟩

end
end AffineShiftedStrip
