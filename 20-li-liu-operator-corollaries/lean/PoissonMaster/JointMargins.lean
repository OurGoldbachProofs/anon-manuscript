import PoissonMaster.SignHalf
import PoissonMaster.SignTwo
import PoissonMaster.SignThree

namespace PoissonMaster.SOS.Joint
set_option maxHeartbeats 2000000

/-- The account includes both residual fees. A lower limiting probability q
enters with slope −b d / unit. -/
def Certificate (b k p : ℚ) : Prop :=
  ∃ (n : ℕ) (shape : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram),
    p = n / 10^7 ∧ test b k n shape u o d gs = true

theorem certify {b k p : ℚ} {n : ℕ} {shape : List ℚ} {u : Row} {o d : ℤ} {gs : List Gram}
    (h : test b k n shape u o d gs = true) (he : p = n / 10^7) :
    Certificate b k p := ⟨n,shape,u,o,d,gs,he,h⟩

theorem thresholds :
    Certificate (3/5) 2 (166836/10^6) ∧ Certificate (6/13) (5/2) (166828/10^6) ∧
    Certificate (4/7) 2 (126386/10^6) ∧ Certificate (4/9) (5/2) (126319/10^6) ∧
    Certificate (1/2) 2 (25/1000) ∧ Certificate (2/5) (5/2) (24/1000) :=
  ⟨certify soThree (by norm_num),certify uspThree (by norm_num),
    certify soTwo (by norm_num),certify uspTwo (by norm_num),
    certify soHalf (by norm_num),certify uspHalf (by norm_num)⟩

theorem extract {b k p : ℚ} (h : Certificate b k p) (hb : 0 < b) :
    ∃ (n : ℕ) (shape : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram),
      test b k n shape u o d gs = true ∧ p = n / 10^7 ∧
      0 < (accounts b k n shape u o d gs).2 ∧
      ∀ q : ℝ, ((accounts b k n shape u o d gs).2:ℝ) +
        (b:ℝ)*d/(unit:ℝ)*((p:ℝ)-q) ≤ 0 → (p:ℝ) < q := by
  obtain ⟨n,sh,u,o,d,gs,eq,pass⟩ := h
  have h := pass
  rw [test] at h
  obtain ⟨_,_,_,hd,_,_,_,_,hm⟩ := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  refine ⟨n,sh,u,o,d,gs,pass,eq,hm,?_⟩
  intro q bound
  have hx : 0 < ((accounts b k n sh u o d gs).2:ℝ) := by exact_mod_cast hm
  by_contra! bad
  have hp : 0 < (unit:ℝ) := by norm_num [unit]
  exact (add_pos_of_pos_of_nonneg hx
    (mul_nonneg (by positivity) (sub_nonneg.mpr bad))).not_ge bound

end PoissonMaster.SOS.Joint
