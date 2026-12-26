import FixedResidueHughes.CycleBalance

namespace FixedResidueHughes
open Finset

/-- A largest congruence class supplies the translates, independently
of the modulus on which the final correlation is evaluated. -/
theorem richFibre {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (ht : t.Nonempty) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, s.card ≤ t.card * (s.filter fun x => f x = y).card := by
  obtain ⟨y,hy,h⟩ := exists_max_image t (fun z => (s.filter fun x => f x = z).card) ht
  refine ⟨y,hy,?_⟩
  calc
    s.card = ∑ z ∈ t, (s.filter fun x => f x = z).card :=
      card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _z ∈ t, (s.filter fun x => f x = y).card := sum_le_sum h
    _ = _ := by simp

theorem equalShiftClass (m a b u v w z : ℤ)
    (h : m ∣ (a*u+b*v)-(a*w+b*z)) : m ∣ a*(u-w)+b*(v-z) := by
  convert h using 1
  ring

/-- Isolate a coordinate by a divisor occurring in no other denominator. -/
theorem privateFactor (a x y m : ℤ) (h : a*x + m*y=0)
    (hcop : IsCoprime m a) (hx : |x| < m) : x=0 := by
  have hd : m ∣ a*x := ⟨-y,by linarith⟩
  have hd' := hcop.dvd_of_dvd_mul_left hd
  by_contra hn
  have ha : m ∣ |x| := by
    rcases le_total 0 x with hp|hp
    · rwa [abs_of_nonneg hp]
    · rwa [abs_of_nonpos hp,dvd_neg]
  have hh : m ≤ |x| := Int.le_of_dvd (abs_pos.mpr hn) ha
  linarith

theorem fourthSlope (l v b C k : ℤ) (h : v*l^2=b+k*C) (hn : ¬ C ∣ b) :
    l^2 ∣ b+k*C ∧ b+k*C ≠ 0 := by
  refine ⟨⟨v,by rw [← h,mul_comm]⟩,fun hz => hn ⟨-k,by linarith⟩⟩

/-- The two extra denominators can be counted as divisors at a fixed
nonzero residue. The other roots need only fill the rest of the union. -/
theorem extraPositions (r T C a b c d g : ℚ)
    (h : a+b+c+d ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (C-2*T+2*(a+b)) + 2*(4*r-T) - (4*r-c-d) + (g-a-b-c-d)
      ≤ C-2*T-2*(T-2*r)+4*g := by linarith

theorem blockLoss (s g t a k l : ℚ) (hg : 0 ≤ g) (hk : 2 ≤ k)
    (hl : l ≤ 2*g) (h : k*s < t-a) :
    k*(s-g) < t-l-a := by linarith [mul_le_mul_of_nonneg_right hk hg]

theorem exposedDenominator (r T s g : ℚ) (h : T+2*s < 4*r) (hg : g < s) :
    T < 4*r-2*g := by linarith

theorem fourVolume (r T s g C : ℚ) (hg : 0 ≤ g) (h : 8*s+C/2 < 2*T+2*(T-2*r))
    (hd : 8*s < C/2) :
    8*(s-g) < C/2 ∧ 8*(s-g) + C/2 < 2*T+2*(T-2*r)-4*g := by
  constructor <;> linarith

theorem carrierIdentity (r δ η : ℚ) :
    let b := 2*r-δ-η
    let T := 4*r-b
    2*r-(4*r-T) = δ+η ∧ 2*T+2*(T-2*r) = 4*r+4*(δ+η) := by
  dsimp only
  constructor <;> ring

theorem twoShiftProjection (T d u v w s C : ℚ) (ha : u+2*s < T)
    (hb : v+4*s < T) (hc : w+8*s < 2*T) (h : C=d-u-v-w)
    (hu : 8*s+C/2 < 2*T) (hl : 8*s < C/2) :
    d+30*s < 8*T ∧ 8*s < T := by constructor <;> linarith

theorem fourShiftProjection (T d u v w s C t : ℚ) (ha : u+2*s < 2*T)
    (hb : v+4*s < 2*T) (hc : w+8*s < 4*T) (h : C=d-u-v-w)
    (hu : 8*s+C/2 < 2*T+2*t) (hl : 8*s < C/2) :
    d+30*s < 12*T+4*t ∧ 8*s < T+t := by constructor <;> linarith

theorem newCaps (r δ s : ℚ) :
    (2*δ < r → 5*r+7*δ/2-1/4 < s → 8*s < 2*r+2*δ → δ < 1/51) ∧
    (2*δ < r → 9*r+15*δ/2-1/4 < s → 8*s < 2*r+4*δ → δ < 1/98) ∧
    (3*δ < 2*r → 9*r+15*δ/2-1/4 < s →
     1/2+δ-2*r+30*s < 12*(2*r+δ)+4*δ → δ < 7/576) := by
  refine ⟨fun _ _ _ => ?_,fun _ _ _ => ?_,fun _ _ _ => ?_⟩ <;> linarith

end FixedResidueHughes
