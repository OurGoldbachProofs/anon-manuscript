import ZariskiCancellationCharZeroDimThree.ZczKOpenChart
import ZariskiCancellationCharZeroDimThree.ZczKShears

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable (k : Type) [Field k]

/-- The cylinder of the Russell cubic has full Derksen algebra. -/
theorem cylinder_DK : DK k (A k) = ⊤ := by
  obtain ⟨e,he⟩ := evaluation (k := k) (fun _ => 1) one_ne_zero
  have he0 : e (x k) = 1 := he 0
  obtain ⟨D,hx,hy,hz,ht,hw⟩ := tangent (k := k) 0 0 0 0 1 (by ring)
  have h : Dies D (w k) := Dies.back (by rw [hw]; exact Dies.one)
  have hD := lndCriterion D (Dies.zero hx) (Dies.zero hy) (Dies.zero hz) (Dies.zero ht) h
  have hn : D ≠ 0 := by
    intro h0
    have hu := congrArg e hw
    simp [h0] at hu
  obtain ⟨F,hF,_,hFy,_,hFw⟩ := shearY k
  have hm : F ≠ 0 := by
    intro h0
    have hu := congrArg e hFy
    simp [h0,he0] at hu
  have hd := lndKer_le_DK hn hD
  apply top_unique
  intro u _
  exact induction (fun a => a ∈ DK k (A k)) (DK k (A k)).algebraMap_mem
    (fun _ _ => (DK k (A k)).add_mem) (fun _ _ => (DK k (A k)).mul_mem)
    (hd hx) (hd hy) (hd hz) (hd ht) (lndKer_le_DK hm hF hFw) u

end

end ZariskiCancellationCharZeroDimThree.Cubic
