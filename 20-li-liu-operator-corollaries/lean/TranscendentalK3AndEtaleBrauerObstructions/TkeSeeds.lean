import TranscendentalK3AndEtaleBrauerObstructions.TkeSection
import TranscendentalK3AndEtaleBrauerObstructions.TkeInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic.Four

def Seed (p : ℕ) : Prop :=
  ∃ (b c d u v w : ℤ) (k : ℕ) (m : ℤ), (p:ℤ)^(2*k+1) ∣ quart b c d ∧
    slope b c d u v w = (p:ℤ)^k*m ∧ ¬ (p:ℤ) ∣ m

theorem seeds (finiteField : GoodSections quart slope) (p : ℕ) (h : p.Prime) :
    Seed p := by
  by_cases e : p = 37
  · subst p
    exact ⟨-6,20,8,1,0,0,0,-222836535648,by decide +kernel⟩
  by_cases l : 11 < p
  · obtain ⟨b,c,d,u,v,w,a,z⟩ := finiteField p h l e
    exact ⟨b,c,d,u,v,w,0,slope b c d u v w,by simpa using a,by simp,z⟩
  have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    have := h.two_le
    interval_cases p <;> first | omega | contradiction
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact ⟨-4,1,10,1,0,0,4,-116380095585,by decide +kernel⟩
  · exact ⟨84,-14,2,1,0,0,3,-11708730272,by decide +kernel⟩
  · exact ⟨7,0,19,1,0,0,0,-13910263529016,by decide +kernel⟩
  · exact ⟨15,17,-2,1,0,0,0,162912115944,by decide +kernel⟩
  · exact ⟨-14,-11,-6,1,0,0,0,187930269312,by decide +kernel⟩

variable {p : ℕ} [Fact p.Prime]

theorem normBound {n m : ℤ} {k : ℕ} (a : (p:ℤ)^(2*k+1) ∣ n) (z : ¬(p:ℤ) ∣ m) :
    ‖(n:ℤ_[p])‖ < ‖(((p:ℤ)^k*m:ℤ):ℤ_[p])‖^2 := by
  have em : ‖(m:ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) <|
    le_of_not_gt (fun h => z ((PadicInt.norm_int_lt_one_iff_dvd m).mp h))
  have ep : ‖(p:ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have pos : 0 < ‖(p:ℤ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (n := 2*k+1) (k := n)).mpr a
  rw [← PadicInt.norm_p_pow, norm_pow, pow_succ, mul_comm 2 k, pow_mul] at h
  push_cast
  rw [norm_mul,em,mul_one,norm_pow]
  exact h.trans_lt (mul_lt_of_lt_one_right (by positivity) ep)

end Bielliptic.Four
end TranscendentalK3AndEtaleBrauerObstructions
