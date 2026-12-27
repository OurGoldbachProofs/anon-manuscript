module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRational

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem integer_mahler (m : ℕ) : ¬ ZNumber (m:ℝ) := by
  simpa [ZNumber] using no_integer (p := 3) (q := 2) (m := m) (by decide) (by decide) (by decide)

theorem mahler_rational_test {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ZNumber ((a:ℝ)/b) ↔ ∀ n : ℕ, (a*3^n) % (b*2^n)*2 < b*2^n := by
  simpa [ZNumber] using rational_test (p := 3) (q := 2) ha hb (by decide)

def escapes (a b d : ℕ) : Bool :=
  (List.range (d+1)).any fun n => decide (b*2^n ≤ (a*3^n) % (b*2^n)*2)

theorem escape_sound {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (he : escapes a b d) :
    ¬ ZNumber ((a:ℝ)/b) := by
  intro h
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp he
  exact ((mahler_rational_test ha hb).mp h i).not_ge (of_decide_eq_true hi)

theorem small_rationals {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 32) (hb' : b ≤ 32) : ¬ ZNumber ((a:ℝ)/b) := by
  have cert : ∀ i j : Fin 32, escapes (i.val+1) (j.val+1) 32 = true := by decide +kernel
  have h := cert ⟨a-1,by omega⟩ ⟨b-1,by omega⟩
  simp only [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at h
  exact escape_sound ha hb h

end Iwm
