import EquivariantIwasawaTwists.Series

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
open PowerSeries Finset
noncomputable section
variable {R k : Type} [CommRing R] [Field k]

/-- Image of the two sign evaluations in an arbitrary coefficient ring. -/
theorem gluing (u v : R) : (∃ a b : R, a+b = u ∧ a-b = v) ↔ (2:R) ∣ u-v := by
  constructor
  · rintro ⟨a,b,rfl,rfl⟩
    exact ⟨b,by ring⟩
  · rintro ⟨b,h⟩
    exact ⟨u-b,b,by ring,by linear_combination h⟩

theorem integral_wall (red : R →+* k) (two : red 2 = 0) :
    ¬ ∃ a b : R, a+b = 1 ∧ a-b = 0 := by
  rw [gluing]
  rintro ⟨b,h⟩
  have := congrArg red h
  simp [two] at this

theorem odd_gluing (u v : R) (h : IsUnit (2:R)) : ∃ a b, a+b = u ∧ a-b = v :=
  (gluing u v).mpr h.dvd

namespace Series
variable {ι : Type} [Fintype ι]

theorem factors {π : R →+* k} (u : ι → PowerSeries R) (d : ι → ℕ)
    (good : ∀ i, Good π (u i) (d i)) : Good π (∏ i, u i) (∑ i, d i) := by
  classical
  suffices ∀ s : Finset ι, Good π (∏ i ∈ s, u i) (∑ i ∈ s, d i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit isUnit_one
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact product (good i) ih

theorem compare {p : R} (π : R →+* k) (hp : π p = 0) {f g : PowerSeries R}
    {m l r : ℕ} (a : Good π f l) (b : Prepared p g m r)
    (u v : ι → PowerSeries R) (d e : ι → ℕ)
    (hu : ∀ i, Good π (u i) (d i)) (hv : ∀ i, Good π (v i) (e i))
    (congr : PowerSeries.map π (f * ∏ i, u i) = PowerSeries.map π (g * ∏ i, v i)) :
    m = 0 ∧ l + ∑ i, d i = r + ∑ i, e i := by
  have x := product a (factors u d hu)
  have y := factors v e hv
  unfold Good at x y
  rw [congr,map_mul,order_mul,y] at x
  have zero : m = 0 := by
    by_contra nz
    have van : PowerSeries.map π g = 0 := by
      obtain ⟨D,t,_,rfl⟩ := b
      simp [map_mul,map_pow,map_C,hp,zero_pow nz]
    rw [van,order_zero,top_add] at x
    exact (ENat.natCast_ne_top _) x.symm
  have z := (detect π hp b (n := r)).mpr ⟨zero,rfl⟩
  unfold Good at z
  rw [z,← Nat.cast_add] at x
  exact ⟨zero,Nat.cast_injective x.symm⟩

/-- The first coefficient of the reduced Euler factor after a change of
generator of index s. -/
theorem euler [DecidableEq k] (c : k) (s : ℕ) (hs : 0 < s) :
    (1 - C c * (1 + X^s) : PowerSeries k).order =
      if c = 1 then (s : ℕ∞) else 0 := by
  classical
  split_ifs with e
  · rw [e,map_one,one_mul,show (1 : PowerSeries k) - (1+X^s) = -X^s by ring]
    rw [order_neg,order_X_pow]
  · have hu : IsUnit (1-C c * (1+X^s) : PowerSeries k) := by
      rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
      simp [zero_pow hs.ne',sub_ne_zero.mpr (Ne.symm e)]
    have v := unit (π := RingHom.id k) hu
    unfold Good at v
    simpa using v

end Series
end
end EquivariantIwasawaTwists
