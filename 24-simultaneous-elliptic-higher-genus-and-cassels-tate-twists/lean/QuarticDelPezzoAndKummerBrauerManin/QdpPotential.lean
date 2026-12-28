module
public import QuarticDelPezzoAndKummerBrauerManin.QdpOrbits
public import QuarticDelPezzoAndKummerBrauerManin.QdpStabilizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] [Fintype G] {A : Action G} {z : Chain G}

def transport (A : Action G) (z : Chain G) (g : G) (i : Slot) (v : ℤ) :=
  A.s g i * v + 2*z g i

omit [Fintype G] in
theorem Cocycle.transport_mul (hz : Cocycle A z) (g h : G) (i : Slot) (v : ℤ) :
    transport A z (g*h) i v = transport A z g (A.p h i) (transport A z h i v) := by
  simp only [transport, A.twist, hz.comp]
  ring

theorem Cocycle.path_independent (hz : Cocycle A z) (i : Slot) (g h : G)
    (he : A.p g i = A.p h i) :
    transport A z g i (seed A z i) = transport A z h i (seed A z i) := by
  have hp : A.p (g⁻¹*h) i = i := by rw [A.perm, ← he, A.undo]
  have ht : transport A z (g⁻¹*h) i (seed A z i) = seed A z i :=
    (hz.seed_eq i _ hp).symm
  have e := hz.transport_mul g (g⁻¹*h) i (seed A z i)
  rw [mul_inv_cancel_left, hp, ht] at e
  exact e.symm

noncomputable def potential (A : Action G) (z : Chain G) (i : Slot) :=
  transport A z (path A i) (base A i) (seed A z (base A i))

theorem Cocycle.integrate (hz : Cocycle A z) : Integrates A z (potential A z) := by
  intro g i
  change potential A z (A.p g i) = transport A z g i (potential A z i)
  unfold potential
  rw [base_fixed, hz.path_independent (base A i) (path A (A.p g i)) (g*path A i)
    (by rw [A.perm, path_spec, ← base_fixed A g i, path_spec]), hz.transport_mul, path_spec]

omit [Fintype G] in
theorem potential_inactive (A : Action G) (z : Chain G) (i : Slot) (h : ¬ A.Active i) :
    potential A z i % 2 = 0 := by
  have q : ¬ A.Active (base A i) := by
    intro e
    exact h (by simpa only [path_spec] using A.movesActive (path A i) e)
  simp only [potential, transport, seed, dite_eq_right q, mul_zero, zero_add]
  omega

omit [Fintype G] in
theorem Integrates.loop_value {v : Slot → ℤ} (hv : Integrates A z v)
    {i : Slot} {g : G} (hp : A.p g i = i) (hs : A.s g i = -1) : v i = z g i := by
  have e := hv g i
  rw [hp, hs] at e
  omega

end Qdp
