module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseInterfaces
public import ErdosStrausSierpinskiAndEgyptianSystems.EseLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k N B : ℕ}

theorem losses_eq (k N : ℕ) :
    Inputs.losses k N = (Inputs.count N (fun n => ¬ Sol k n) : ℝ) := rfl

theorem count_mono {P Q : ℕ → Prop} (h : ∀ n, 2 ≤ n → P n → Q n) :
    Inputs.count N P ≤ Inputs.count N Q := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨a,h n (Finset.mem_Icc.mp a).1 b⟩

theorem bad_missed {p : ℕ} (hp : 0 < p) (h : ¬ Sol 4 p) :
    Inputs.missed B p := by
  rintro ⟨a,b,t,ha,hb,ht,_,d⟩
  apply h
  exact linearA hp ha ht hb (by simpa only [mul_assoc, mul_comm, mul_left_comm,
    add_comm] using d)

theorem progression_missed (N B : ℕ) :
    Inputs.count N (fun p => Inputs.dyadic N p ∧ ¬ Sol 4 p) ≤
    Inputs.count N (fun p => Inputs.dyadic N p ∧ Inputs.missed B p) :=
  count_mono fun _ hp h => ⟨h.1,bad_missed (by omega) h.2⟩

theorem primeTransfer (h : Inputs.Murakami) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
      (Inputs.count N (fun p => Inputs.dyadic N p ∧ ¬ Sol 4 p) : ℝ) ≤
        Inputs.scale N (c * Inputs.threeQuarters N) := by
  obtain ⟨K,hK,T⟩ := h
  obtain ⟨c,hc,L,u⟩ := T K hK le_rfl
  exact ⟨c,hc,L,fun N hN =>
    le_trans (Nat.cast_le.mpr (progression_missed N (Inputs.cutoff K N))) (u N hN)⟩

end Ese
