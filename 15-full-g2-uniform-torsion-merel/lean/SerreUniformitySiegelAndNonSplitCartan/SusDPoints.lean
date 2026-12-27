import SerreUniformitySiegelAndNonSplitCartan.SusDEigen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open MulAction Projectivization
variable {K : Type} [Field K]

theorem fixed_mk (g : GL (Fin 2) K) (v : Fin 2 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ fixedBy (Projectivization K (Fin 2 → K)) g ↔
      ∃ r : K, g.val *ᵥ v = r • v := by
  change g • Projectivization.mk K v hv = Projectivization.mk K v hv ↔ _
  rw [Projectivization.smul_mk,Projectivization.mk_eq_mk_iff']
  exact exists_congr fun _ => eq_comm

theorem two_fixed {p : ℕ} [Fact p.Prime] [CharP K p]
    (g : GL (Fin 2) K) (hc : p.Coprime (orderOf g))
    (hn : ∀ r : K, g.val ≠ r • (1 : Matrix (Fin 2) (Fin 2) K))
    (r : K) (hr : r^2 = -g.val.det + g.val.trace * r) :
    Nat.card (fixedBy (Projectivization K (Fin 2 → K)) g) = 2 := by
  let s := g.val.trace - r
  have hs : s^2 = -g.val.det + g.val.trace * s := by
    unfold s
    linear_combination hr
  have hne : r ≠ s := by
    intro h
    unfold s at h
    have ht : g.val.trace = 2*r := by linear_combination -h
    have hd : g.val.det = r^2 := by rw [ht] at hr; linear_combination hr
    obtain ⟨a,ha⟩ := repeated_scalar g hc r ht hd
    exact hn a ha
  obtain ⟨v,hv,hv'⟩ := (eigen_test _ _).mpr hr
  obtain ⟨w,hw,hw'⟩ := (eigen_test _ _).mpr hs
  rw [Nat.card_coe_set_eq,Set.ncard_eq_two]
  refine ⟨Projectivization.mk K v hv,Projectivization.mk K w hw,?_,?_⟩
  · intro he
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ..).mp he
    have eq : r • v = s • v := by
      rw [← hv',← ha,Matrix.mulVec_smul,hw',smul_comm]
    exact hne (smul_left_injective K hv eq)
  · ext l
    induction l using Projectivization.ind with
    | h u hu =>
      rw [fixed_mk,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨t,ht⟩
        have he := (eigen_test g.val t).mp ⟨_,hu,ht⟩
        have hts : (t-r)*(t-s) = 0 := by unfold s; linear_combination he - hr
        rcases mul_eq_zero.mp hts with h|h
        · rw [sub_eq_zero.mp h] at ht
          exact Or.inl (eigen_unique _ hn _ _ hu hv r ht hv')
        · rw [sub_eq_zero.mp h] at ht
          exact Or.inr (eigen_unique _ hn _ _ hu hw s ht hw')
      · rw [← fixed_mk g u hu]
        rintro (h|h)
        · rw [h,fixed_mk]; exact ⟨_,hv'⟩
        · rw [h,fixed_mk]; exact ⟨_,hw'⟩

end SerreUniformitySiegelAndNonSplitCartan
