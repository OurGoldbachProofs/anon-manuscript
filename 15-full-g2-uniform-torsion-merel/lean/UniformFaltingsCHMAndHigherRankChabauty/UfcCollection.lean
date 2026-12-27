import UniformFaltingsCHMAndHigherRankChabauty.UfcInterfaces
import UniformFaltingsCHMAndHigherRankChabauty.UfcHomogeneous

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

section Rational
variable [CharZero K]

theorem liftTwist (g : ℤ[X]) (x : ℚ) {d u : ℤ}
    (h : binary g x.num x.den = d*u^2) (hm : Even g.natDegree) :
    ∃ v : K, (g.map (Int.castRingHom K)).eval (x : K) = d*v^2 := by
  have hq : (x.den : K) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hv := clearing (Int.castRingHom K) g x.num (x.den : ℤ) (by simp)
  obtain ⟨m,hm⟩ := hm
  rw [h,hm,pow_add] at hv
  simp only [map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,← Rat.cast_def] at hv
  refine ⟨(u : K)/(x.den : K)^m, ?_⟩
  field_simp
  linear_combination -hv

def lineSet (g h : ℤ[X]) : Set ℚ :=
  {x | ∃ y : ℚ, y^2 = ((g*h).map (Int.castRingHom ℚ)).eval x}

def twistSet (g h : K[X]) (d : ℤ) : Set ℚ :=
  {x | ∃ u v : K, g.eval (x : K) = d*u^2 ∧ h.eval (x : K) = d*v^2}

theorem liftCollection (g h : ℤ[X]) (hs : g.natDegree + h.natDegree = 6)
    (hm : g.natDegree = 2 ∨ g.natDegree = 4) :
    lineSet g h ⊆ ⋃ d ∈ choices g h,
      twistSet (g.map (Int.castRingHom K)) (h.map (Int.castRingHom K)) d := by
  rintro x ⟨y,hy⟩
  obtain ⟨d,hd,u,v,hu,hv⟩ := rationalDescent (by omega) hs hy
  obtain ⟨hg,hh⟩ := (infinityOrders hs (by omega) (by omega)).mpr (by omega)
  obtain ⟨a,ha⟩ := liftTwist (K := K) g x hu hg
  obtain ⟨b,hb⟩ := liftTwist (K := K) h x hv hh
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd,a,b,ha,hb⟩⟩

theorem chabautySum (g h : ℤ[X]) (hs : g.natDegree + h.natDegree = 6)
    (hm : g.natDegree = 2 ∨ g.natDegree = 4)
    {cap : ℤ → ℕ} (hc : EllipticChabauty (g.map (Int.castRingHom K))
      (h.map (Int.castRingHom K)) (choices g h) cap) (hr : g.resultant h ≠ 0)
    (s : Finset ℚ) (hsub : (s : Set ℚ) ⊆ lineSet g h) :
    s.card ≤ ∑ d ∈ (choicesFinite hr (by omega)).toFinset, cap d := by
  classical
  let t (d : ℤ) := s.filter (fun x => x ∈ twistSet
    (g.map (Int.castRingHom K)) (h.map (Int.castRingHom K)) d)
  have hcov : s ⊆ (choicesFinite hr (by omega)).toFinset.biUnion t := by
    intro x hx
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp (liftCollection (K := K) g h hs hm (hsub hx))
    obtain ⟨hd',hh⟩ := Set.mem_iUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨d,(by simpa using hd'),Finset.mem_filter.mpr ⟨hx,hh⟩⟩
  apply (Finset.card_le_card hcov).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro d hd
  exact hc d (by simpa using hd) _ (fun _ h₁ => (Finset.mem_filter.mp h₁).2)

end Rational

theorem reverseEquation (g : K[X]) (x : K) (hx : x ≠ 0) :
    g.reverse.eval x⁻¹ * x^g.natDegree = g.eval x := by
  let _ := invertibleOfNonzero hx
  simpa [invOf_eq_inv,eval₂_at_apply] using eval₂_reverse_mul_pow (RingHom.id K) x g

theorem reciprocalTwist (g : K[X]) (x u d : K) (hx : x ≠ 0) {k : ℕ}
    (hk : g.natDegree = 2*k) :
    g.eval x = d*u^2 ↔ g.reverse.eval x⁻¹ = d*(u/x^k)^2 := by
  rw [← reverseEquation g x hx,hk,mul_comm 2,pow_mul]
  field_simp

variable [CharZero K]

theorem boundaryEtale (g : K[X]) (hg : g ≠ 0) {d u : K}
    (h : g.reverse.eval 0 = d*u^2) : 2*d*u ≠ 0 := by
  have hn : d*u^2 ≠ 0 := by
    rw [← h,← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hg
  exact mul_ne_zero (mul_ne_zero two_ne_zero (left_ne_zero_of_mul hn))
    (fun h0 => hn (by simp [h0]))

theorem twoSheets {g h : K[X]} {x y d u v : K}
    (hs : (g*h).Separable) (ha : cover g h x y d u v) :
    ∃ S : Finset (K × K), S.card = 2 ∧ ∀ z, z ∈ S ↔ cover g h x y d z.1 z.2 := by
  classical
  have hn : (u,v) ≠ (-u,-v) := by
    intro he
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    rcases squareRootEtale hs ha with h1 | h2
    · exact h1.1 (by linear_combination d*hu)
    · exact h2.1 (by linear_combination d*hv)
  refine ⟨{(u,v),(-u,-v)},by rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hn),Finset.card_singleton],?_⟩
  rintro ⟨a,b⟩
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ha
    · simpa [cover] using ha
  · exact deckPair hs ha

end

end Ufc
