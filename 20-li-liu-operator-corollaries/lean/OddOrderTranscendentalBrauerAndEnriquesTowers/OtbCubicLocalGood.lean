import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicLocalHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic

/-- Two coefficients in the same cube class give a point supported on their coordinates. -/
theorem pair_point {K : Type*} [CommRing K] {a b c d x y : K} {i j : Fin 4}
    (hne : i ≠ j) (hy : y ≠ 0)
    (e : ![a,b,c,d] i * x^3 + ![a,b,c,d] j * y^3 = 0) : Soluble a b c d := by
  let f : Fin 4 → K := ![a,b,c,d]
  let s : Fin 4 → K := fun k => if k = i then x else if k = j then y else 0
  have he : ∑ k, f k * s k ^ 3 = 0 := by
    have eq (k : Fin 4) : f k * s k ^ 3 =
        (if k = i then f k * x^3 else 0) + (if k = j then f k * y^3 else 0) := by
      by_cases hki : k = i
      · subst k
        simp [s,hne]
      by_cases hkj : k = j <;> simp [s,hki,hkj,hne.symm]
    simp only [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact e
  refine ⟨s 0,s 1,s 2,s 3,?_,?_⟩
  · rw [Fin.sum_univ_four] at he
    exact he
  · have hj : s j ≠ 0 := by simpa [s,hne.symm] using hy
    by_contra! h
    exact hj (by fin_cases j <;> simp [h])

variable {p : ℕ} [Fact p.Prime]

/-- Exponents of four units modulo three cannot all be different. -/
theorem cube_cosets (u : Fin 4 → ZMod p) (hu : ∀ i, u i ≠ 0) :
    ∃ (i j : Fin 4) (r : ZMod p), i ≠ j ∧ r ≠ 0 ∧ u i = u j * r^3 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have he (i : Fin 4) : ∃ n : ℕ, (g : ZMod p)^n = u i := by
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 _ (hu i)))
    exact ⟨n,by simpa using congrArg Units.val hn⟩
  choose n hn using he
  let residue : Fin 4 → Fin 3 := fun i => ⟨n i % 3,Nat.mod_lt _ (by decide)⟩
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt residue (by simp)
  have hmod : n i % 3 = n j % 3 := congrArg Fin.val e
  let t (k : Fin 4) := (g : ZMod p)^(n k / 3)
  have ht (k : Fin 4) : t k ≠ 0 := pow_ne_zero _ g.ne_zero
  have eq (k : Fin 4) : u k = (g : ZMod p)^(n k % 3) * (t k)^3 := by
    rw [← hn, show t k = (g : ZMod p)^(n k / 3) from rfl, ← pow_mul, ← pow_add, Nat.mul_comm (n k / 3),
      Nat.mod_add_div]
  refine ⟨i,j,t i / t j,hij,div_ne_zero (ht i) (ht j),?_⟩
  rw [eq i,eq j,hmod,div_pow]
  field_simp [ht]

theorem good_integral {a b c d : ℤ_[p]} (hp : p ≠ 3)
    (ha : PadicInt.toZMod a ≠ 0) (hb : PadicInt.toZMod b ≠ 0)
    (hc : PadicInt.toZMod c ≠ 0) (hd : PadicInt.toZMod d ≠ 0) :
    Soluble a b c d := by
  let f : Fin 4 → ℤ_[p] := ![a,b,c,d]
  have hf (k : Fin 4) : PadicInt.toZMod (f k) ≠ 0 := by
    fin_cases k
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  obtain ⟨i,j,r,hij,hr,he⟩ := cube_cosets _ hf
  let y : ℤ_[p] := -(r.val : ℤ_[p])
  have hy : PadicInt.toZMod y = -r := by simp [y]
  have hne : y ≠ 0 := by
    intro h
    rw [h,map_zero] at hy
    exact hr (by simpa using hy.symm)
  obtain ⟨x,hx⟩ := smooth_lift (a := f i) (b := f j * y^3) hp (hf i) (by
    rw [map_add, map_mul, map_pow, hy, he]
    ring)
  exact pair_point hij hne hx

theorem good_prime {a b c d : ℕ} (hp : p ≠ 3)
    (ha : ¬p ∣ a) (hb : ¬p ∣ b) (hc : ¬p ∣ c) (hd : ¬p ∣ d) :
    Soluble (a : ℚ_[p]) b c d := by
  have hu (m : ℕ) (hm : ¬p ∣ m) : PadicInt.toZMod (m : ℤ_[p]) ≠ 0 := by
    rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact hm
  simpa using integral_point (good_integral hp (hu a ha) (hu b hb) (hu c hc) (hu d hd))

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
