import LabuteMildnessAndTameGaloisSystems.LmtCycleProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def TransitiveCycle (s : Equiv.Perm A) := ∀ i j, ∃ n : ℕ, s^[n] i = j

theorem nonsingular_circuit [Fintype A] (s : Equiv.Perm A) (hs : TransitiveCycle s)
    (u v x : A → F) (hu : ∀ i, u i ≠ 0)
    (h : ∀ i, u i * x i = v i * x (s i))
    (hn : (∏ i, u i) ≠ ∏ i, v i) : x = 0 := by
  obtain ⟨j,hj⟩ := circuit_kill s u v x h hn
  funext i
  obtain ⟨n,e⟩ := hs i j
  have he : x (s^[n] i) = 0 := by rw [e,hj]
  clear e
  induction n with
  | zero => exact he
  | succ n ih =>
    apply ih
    rw [Function.iterate_succ_apply'] at he
    exact (mul_eq_zero.mp ((h _).trans (by rw [he,mul_zero]))).resolve_left (hu _)

end LabuteMildnessAndTameGaloisSystems

end
