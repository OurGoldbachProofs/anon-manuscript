import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Tower

theorem exactOrder {M : List Block} {L : List ℕ} (h : Separate M) (z : Fibre M L) :
    addOrderOf (combine M L z)=order M / (order M).gcd L.length := by
  let m := order M
  have hm : 0 < m := order_pos M
  have : NeZero m := ⟨hm.ne'⟩
  let a : Circle := ↑((1:ℚ)/m)
  have e (n : ℕ) : n • a=↑(n/m:ℚ) := by
    unfold a
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div]
  have p : addOrderOf a=m := by
    apply (addOrderOf_eq_iff hm).mpr
    constructor
    · rw [e]; exact (fraction_zero m m).mpr dvd_rfl
    exact fun n l k t => l.not_ge (Nat.le_of_dvd k ((fraction_zero m n).mp ((e n).symm.trans t)))
  rw [combined h,← e]
  by_cases k : L.length=0
  · simp [k,Nat.div_self (order_pos M)]
  rw [addOrderOf_nsmul' a k,p]

theorem primitiveOrder {M : List Block} {L : List ℕ} (h : Separate M) (z : Fibre M L)
    (k : Nat.Coprime (order M) L.length) : addOrderOf (combine M L z)=order M := by
  rw [exactOrder h,k.gcd_eq_one,Nat.div_one]

end Tower
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
