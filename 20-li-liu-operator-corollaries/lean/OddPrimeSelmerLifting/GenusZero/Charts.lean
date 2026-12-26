import OddPrimeSelmerLifting.PrimeTwist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {G A : Type} [Group G] [CommGroup A]
variable {a b i j r : ℕ} {c d : ℕ → ℕ} {good : ℕ → Prop} {F : ℕ → G}
  {N X H : ℝ} {ζ : ℂ → ℂ} {π : G →* A}

/-- A fixed old local pattern. The signs i,j specify the unramified dimensions.
A nonzero scalar on one old vector witnesses a nonzero localization. -/
def Chart (ℓ : ℕ) [Fact ℓ.Prime] (π : G →* A) (F : ℕ → G) (good : ℕ → Prop)
    (a b i j : ℕ) (c d : ℕ → ℕ) : Prop :=
  ∃ (t : A) (u v : G → ZMod ℓ), (∃ g, π g = t) ∧
    Test π t (min a i) u ∧ Test π t (min b j) v ∧
    ∀ p, p.Prime → good p → π (F p) = t →
      ∃ x y, Change i j x y a b (c p) (d p) ∧
        (u (F p) ≠ 0 → min a i ≤ x) ∧ (v (F p) ≠ 0 → min b j ≤ y)

theorem class_detects (odd : 3 ≤ ℓ) (h : Chart ℓ π F good a b i j c d) :
    ∃ g, ∀ p, Nat.Prime p → primeClass good F g p → Detected a b i j (c p) (d p) := by
  obtain ⟨_,_,_,h₀,hu,hv,hp⟩ := h
  obtain ⟨g,_,all⟩ := hit_both (by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt odd, ZMod.val_zero] at e
    contradiction) hu hv h₀
  refine ⟨g, fun p pp h => ?_⟩
  obtain ⟨ht, hx, hy⟩ := all _ h.2
  obtain ⟨x,y,hc,ex,ey⟩ := hp p pp h.1 ht
  have lx : min a i ≤ x := by
    by_cases e : min a i = 0
    · omega
    exact ex (hx e)
  have ly : min b j ≤ y := by
    by_cases e : min b j = 0
    · omega
    exact ey (hy e)
  have ux := le_min hc.2.2.1 hc.1
  have uy := le_min hc.2.2.2.1 hc.2.1
  rwa [Detected, le_antisymm lx ux, le_antisymm ly uy]

/-- The signs and the single conjugacy class are chosen before the window. -/
theorem one_class (odd : 3 ≤ ℓ) (charts : ∀ i ≤ 1, ∀ j ≤ 1, Chart ℓ π F good a b i j c d)
    (hr : r ≤ 1) (adm : excess a b ≤ r) :
    ∃ g, ∀ p, Nat.Prime p → primeClass good F g p → c p + d p = r := by
  obtain ⟨i,hi,j,hj,h⟩ := choose_signs a b r hr adm
  obtain ⟨g,hg⟩ := class_detects odd (charts i hi j hj)
  exact ⟨g,fun p pp hp => h _ _ (hg p pp hp)⟩

theorem short_twist (odd : 3 ≤ ℓ) {full rank sha phiSha : ℕ → ℕ} {sign : ℕ → ℤ}
    (charts : ∀ i ≤ 1, ∀ j ≤ 1, Chart ℓ π F good a b i j c d)
    (hr : r ≤ 1) (adm : excess a b ≤ r)
    (ct : ∀ p, Nat.Prime p → good p → CasselsTate (c p) (d p) 0 0 0 (full p))
    (kum : ∀ p, Nat.Prime p → good p → Kummer 0 (full p) (rank p) (sha p) (phiSha p))
    (par : ∀ p, Nat.Prime p → good p → r = 1 → FiniteShaParity (sha p))
    (sgn : ∀ p, Nat.Prime p → good p → SignLaw 0 0 (c p) (d p) (sign p))
    (rh : GRH ζ) (est : ∀ g, ∃ s, ChebotarevShortWindow ζ (primeClass good F g) s N X H)
    (hX : 0 < X) (size : (4*H)^2 * Real.log (2*N*X)^4 < X) :
    ∃ g, (∃ p : ℕ, p.Prime ∧ primeClass good F g p ∧ X/2 < p ∧ (p : ℝ) ≤ X) ∧
      ∀ p : ℕ, p.Prime → primeClass good F g p → c p + d p = r ∧
        full p = r ∧ rank p = r ∧ sha p = 0 ∧ phiSha p = 0 ∧ sign p = (-1 : ℤ)^r := by
  obtain ⟨g,hg⟩ := one_class odd charts hr adm
  obtain ⟨_,he⟩ := est g
  refine ⟨g, short_prime rh he hX size, fun p pp hp => ?_⟩
  have h := hg p pp hp
  refine ⟨h, ?_⟩
  simpa using minimal_rank (ct p pp hp.1) (kum p pp hp.1) (par p pp hp.1)
    (sgn p pp hp.1) hr (by simpa using h)

/-- With a rational kernel, test only the other character.
The complementary torsion line is a local input. -/
def TorsionChart (ℓ : ℕ) [Fact ℓ.Prime] (π : G →* A) (F : ℕ → G) (good : ℕ → Prop)
    (a b j : ℕ) (c d : ℕ → ℕ) : Prop :=
  ∃ (t : A) (v : G → ZMod ℓ), (∃ g, π g = t) ∧ Test π t (min b j) v ∧
    ∀ p, Nat.Prime p → good p → π (F p) = t →
      ∃ x y, TorsionChange j x y a b (c p) (d p) ∧
        (v (F p) ≠ 0 → min b j ≤ y)

theorem torsion_class (charts : ∀ j ≤ 1, TorsionChart ℓ π F good a b j c d)
    (hr : r ≤ 1) (adm : torsionFloor a b ≤ r) :
    ∃ g, ∀ p : ℕ, p.Prime → primeClass good F g p → c p + d p = r + 1 := by
  obtain ⟨j,hj,win⟩ := choose_torsion a b r hr adm
  obtain ⟨t,v,⟨g,hg⟩,hv,localize⟩ := charts j hj
  obtain ⟨k,hk,h⟩ := hit_one hv hg
  refine ⟨k, fun p pp hp => ?_⟩
  have ht := (isConj_iff_eq.mp (π.map_isConj hp.2)).symm.trans hk
  obtain ⟨x,y,hy,ev⟩ := localize p pp hp.1 ht
  have lo : min b j ≤ y := by
    by_cases hn : min b j = 0
    · omega
    exact ev (hit_conjugate hv hk h hp.2 hn)
  have hi := le_min hy.1.2.2.2.1 hy.1.2.1
  rw [le_antisymm hi lo] at hy
  exact win x _ _ hy

/-- Necessity uses any actual change. For sufficiency it is enough to
realize the two detected changes, without a free choice of localization. -/
theorem torsion_iff (hr : r ≤ 1)
    (realize : ∀ j ≤ 1, ∃ x c d, TorsionChange j x (min b j) a b c d) :
    (∃ j ≤ 1, ∃ x y c d, TorsionChange j x y a b c d ∧ c+d = r+1) ↔
      torsionFloor a b ≤ r := by
  constructor
  · rintro ⟨_,hj,_,_,_,_,h,he⟩
    have := torsion_lower hj h
    omega
  · intro h
    obtain ⟨j,hj,win⟩ := choose_torsion a b r hr h
    obtain ⟨x,c,d,e⟩ := realize j hj
    exact ⟨j,hj,x,_,c,d,e,win _ _ _ e⟩

end OddPrimeSelmerLifting.GenusZero
