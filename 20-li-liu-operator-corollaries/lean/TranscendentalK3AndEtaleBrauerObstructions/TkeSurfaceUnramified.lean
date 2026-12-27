import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceRamified

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


variable {p : ℕ} [Fact p.Prime]

theorem inert_zero {a b m : ZMod p} (hm : ¬ IsSquare m)
    (h : a^2 - m*b^2 = 0) : a = 0 ∧ b = 0 := by
  by_cases e : b = 0
  · simpa [e] using h
  exact (hm ⟨a/b, by rw [← sq,div_pow,sub_eq_zero.mp h,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 e)]⟩).elim

theorem norm_even {M : ℤ_[p]}
    (base : ∀ x y : ℤ_[p], (PadicInt.toZMod x = 0 → PadicInt.toZMod y = 0 → False) →
      Even (x^2 - M*y^2).valuation)
    (x y : ℤ_[p]) : Even (x^2 - M*y^2).valuation := by
  generalize hk : (x^2 - M*y^2).valuation = k
  induction k using Nat.strong_induction_on generalizing x y with
  | ind k ih =>
    by_cases g : PadicInt.toZMod x = 0 ∧ PadicInt.toZMod y = 0
    · obtain ⟨a,rfl⟩ := div_red.mp g.1
      obtain ⟨b,rfl⟩ := div_red.mp g.2
      rw [show ((p:ℤ_[p])*a)^2 - M*(p*b)^2 = (p:ℤ_[p])^2 * (a^2-M*b^2) by ring] at hk
      by_cases e : a^2 - M*b^2 = 0
      · rw [e,mul_zero,PadicInt.valuation_zero] at hk
        rw [← hk]; exact ⟨0,rfl⟩
      rw [PadicInt.valuation_p_pow_mul 2 _ e] at hk
      have ht := ih (a^2-M*b^2).valuation (by omega) a b rfl
      rw [← hk]
      exact Even.add (show Even 2 from ⟨1,rfl⟩) ht
    · rw [← hk]
      exact base x y (fun a b => g ⟨a,b⟩)

theorem even_factors {a b t : ℤ_[p]} (h : a*b = t) (ht : Even t.valuation)
    (nz : PadicInt.toZMod a = 0 → PadicInt.toZMod b = 0 → False) : Even a.valuation := by
  by_cases e : PadicInt.toZMod a = 0
  · by_cases z : a = 0
    · simp [z]
    have f := nz e
    have n : b ≠ 0 := by rintro rfl; exact f (map_zero _)
    rwa [← h,PadicInt.valuation_mul z n,val_unit f,add_zero] at ht
  rw [val_unit e]; exact ⟨0,rfl⟩

theorem even_charts {M u v x y z : ℤ_[p]} (h : On M u v x y z)
    (hu : PadicInt.toZMod u = 0 → PadicInt.toZMod v = 0 → False)
    (hy : Even (x^2 - M*y^2).valuation) (hz : Even (x^2 - M*z^2).valuation) :
    ∀ a b, (a = u ∨ a = v) → (b = u+v ∨ b = u+2*v) →
      Even (a*b).valuation := by
  have hb (e : PadicInt.toZMod (u+v) = 0) (f : PadicInt.toZMod (u+2*v) = 0) : False := by
    rw [map_add] at e
    rw [map_add,map_mul,map_ofNat] at f
    exact hu (by linear_combination 2*e-f) (by linear_combination f-e)
  intro a b ha hbb
  have ca : Even a.valuation := by
    rcases ha with rfl | rfl
    · exact even_factors h.1 hy hu
    · exact even_factors ((mul_comm _ _).trans h.1) hy (fun x y => hu y x)
  have cb : Even b.valuation := by
    rcases hbb with rfl | rfl
    · exact even_factors h.2 hz hb
    · exact even_factors ((mul_comm _ _).trans h.2) hz (fun x y => hb y x)
  by_cases g : a*b = 0
  · simp [g]
  rw [PadicInt.valuation_mul (left_ne_zero_of_mul g) (right_ne_zero_of_mul g)]
  exact ca.add cb

theorem inert {M u v x y z : ℤ_[p]} (hm : ¬ IsSquare (PadicInt.toZMod M))
    (h : On M u v x y z) (nz : Primitive u v x y z) :
    ∀ a b, (a = u ∨ a = v) → (b = u+v ∨ b = u+2*v) →
      Even (a*b).valuation := by
  have base (x y : ℤ_[p]) (g : PadicInt.toZMod x = 0 → PadicInt.toZMod y = 0 → False) :
      Even (x^2 - M*y^2).valuation := by
    rw [val_unit]; exact ⟨0,rfl⟩
    rw [map_sub,map_pow,map_mul,map_pow]
    exact fun e => g (inert_zero hm e).1 (inert_zero hm e).2
  apply even_charts h _ (norm_even base x y) (norm_even base x z)
  intro a b
  have e := h.map PadicInt.toZMod
  simp only [On,a,b,add_zero,mul_zero] at e
  obtain ⟨hx,hy⟩ := inert_zero hm e.1.symm
  exact nz ⟨a,b,hx,hy,(inert_zero hm e.2.symm).2⟩

noncomputable abbrev eight := PadicInt.toZModPow (p := 2) 3

theorem eight_val {x : ℤ_[2]} (hx : x ≠ 0) : eight x = 0 ↔ 3 ≤ x.valuation := by
  rw [eight,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    PadicInt.mem_span_pow_iff_le_valuation x hx]

theorem four_zero (x : ℤ_[2]) : 4 * eight x = 0 ↔ PadicInt.toZMod x = 0 := by
  rw [← map_ofNat eight 4,← map_mul,div_red,eight,← RingHom.mem_ker,
    PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  rw [show ((2:ℕ):ℤ_[2]) ^ 3 = 4*2 by norm_num,
    mul_dvd_mul_iff_left (by norm_num : (4:ℤ_[2]) ≠ 0)]
  norm_num

theorem two_table : ∀ a b : ZMod (2^3), (4*a = 0 → 4*b = 0 → False) →
    4*(a^2-5*b^2) ≠ 0 ∨ a^2-5*b^2 = 4 := by decide +kernel

theorem dyadic_norm {M : ℤ_[2]} (hm : eight M = 5) (x y : ℤ_[2]) :
    Even (x^2 - M*y^2).valuation := by
  apply norm_even
  intro a b hn
  have g := two_table (eight a) (eight b) (by simpa only [four_zero] using hn)
  rw [← hm,← map_pow,← map_pow,← map_mul,← map_sub,Ne,four_zero] at g
  rcases g with g|g
  · rw [val_unit g]; exact ⟨0,rfl⟩
  let c := a^2 - M*b^2
  have hc : c ≠ 0 := by
    intro h
    change eight c = 4 at g
    rw [h,map_zero] at g
    exact (by decide : (0:ZMod (2^3)) ≠ 4) g
  have small : ¬ 3 ≤ c.valuation := by
    rw [← eight_val hc,g]; decide
  have large : 3 ≤ ((2:ℤ_[2])*c).valuation := by
    rw [← eight_val (mul_ne_zero (by norm_num) hc),map_mul,map_ofNat,g]
    decide
  rw [PadicInt.valuation_mul (by norm_num) hc,
    show (2:ℤ_[2]).valuation = 1 by simpa using PadicInt.valuation_p (p := 2)] at large
  exact ⟨1,show c.valuation = 1+1 by omega⟩

theorem dyadic_edge_table : ∀ u v : ZMod (2^3), 4*u = 0 → 4*v = 0 →
    u*v = 0 ∨ (u+v)*(u+2*v) = 0 := by decide +kernel

theorem dyadic_zero_table : ∀ a b : ZMod (2^3), 0 = a^2-5*b^2 → 4*a = 0 := by
  decide +kernel

theorem dyadic_edge {M u v x y z : ℤ_[2]} (hm : eight M = 5) (h : On M u v x y z)
    (nz : Primitive u v x y z) (hu : PadicInt.toZMod u = 0) (hv : PadicInt.toZMod v = 0) :
    False := by
  have e := h.map eight
  rw [On,hm] at e
  have g := dyadic_edge_table _ _ ((four_zero u).mpr hu) ((four_zero v).mpr hv)
  rw [e.1,e.2] at g
  have hx : PadicInt.toZMod x = 0 := by
    rw [← four_zero]
    rcases g with g|g
    · exact dyadic_zero_table _ _ g.symm
    · exact dyadic_zero_table _ _ g.symm
  have m : PadicInt.toZMod M ≠ 0 := by rw [Ne,← four_zero,hm]; decide
  have s := h.map PadicInt.toZMod
  simp [On,hu,hv,hx,m] at s
  exact nz ⟨hu,hv,hx,s.1,s.2⟩

theorem dyadic {M u v x y z : ℤ_[2]} (hm : eight M = 5) (h : On M u v x y z)
    (nz : Primitive u v x y z) :
    ∀ a b, (a = u ∨ a = v) → (b = u+v ∨ b = u+2*v) →
      Even (a*b).valuation :=
  even_charts h (dyadic_edge hm h nz) (dyadic_norm hm x y) (dyadic_norm hm x z)

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
