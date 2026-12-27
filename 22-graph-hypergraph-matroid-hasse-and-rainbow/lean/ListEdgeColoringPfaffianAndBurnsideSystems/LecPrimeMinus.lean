import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewMoment
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompletePaint
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignComplete

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Minus

theorem signed {m d p : ℕ} [Fact p.Prime] (hp : p = 2*m+1)
    (hd : d+1 = 2*m) (J : Anti.I m ≃ Option (Fin d)) :
    Rounds.signed (Fin d) ≠ 0 := by
  have hn : Odd d := ⟨m-1, by omega⟩
  have h := pf_unit J hp hd
  rw [Sign.pfaffian_count] at h
  have h0 : Sign.signedCount J (Complete.flags d) ≠ 0 := by
    intro hz
    simp [hz] at h
  have hq : Sign.ordered J (Complete.flags d) ≠ 0 := by
    rw [← Sign.pfaffian_ordered, Sign.pfaffian_count]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Int.cast_ne_zero.mpr h0)
  intro he
  rw [Complete.ordered_signed _ hn, he, Int.cast_zero, mul_zero, mul_zero] at hq
  exact hq rfl

end Minus

/-- Order p−1, hence degree p−2, including the single edge when p=3. -/
theorem prime_minus {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) :
    Complete.Thresholds (p-2) k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := ho
  have := hp.two_le
  have hd : p-2+1 = 2*m := by omega
  let J := (Anti.mirror m).trans ((finCongr hd.symm).trans finSuccEquivLast)
  have he := Minus.signed hm hd J
  have hodd : Odd (Fintype.card (Fin (p-2))) := by
    rw [Fintype.card_fin]
    exact ⟨m-1, by omega⟩
  simpa only [Fintype.card_fin] using Complete.thresholds_of_signed hodd he k

end Lec
