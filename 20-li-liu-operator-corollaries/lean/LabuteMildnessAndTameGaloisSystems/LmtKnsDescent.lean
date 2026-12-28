import LabuteMildnessAndTameGaloisSystems.LmtKnsProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {G D : Type} [Group G] [Group D]

theorem exclude_product (f : G →* D) (x y : D)
    (hx : x ≠ 1)
    (detect : ∀ a u v, f u = x → f v = y → (commutatorElement.bracket ((commutatorElement.bracket (a) (u))) (a)) = 1 → (commutatorElement.bracket ((commutatorElement.bracket (a) (v))) (a)) = 1 → f a = 1)
    {H : Subgroup G} (k : RecursiveProduct H) :
    ∀ u ∈ H, ∀ v ∈ H, f u = x → f v = y → False := by
  induction k with
  | base =>
    intro u hu v _ h _
    rw [Subgroup.mem_bot.mp hu,map_one] at h
    exact hx h.symm
  | step H A B _ _ hn ha cover _ ih =>
    intro u hu v hv fx fy
    have flat (a : G) (aa : a ∈ A) : f a = 1 :=
      detect a u v fx fy
        (commutatorElement_eq_one_iff_mul_comm.mpr (ha _ (hn a aa u hu) _ aa))
        (commutatorElement_eq_one_iff_mul_comm.mpr (ha _ (hn a aa v hv) _ aa))
    obtain ⟨a,aa,b,hb,rfl⟩ := cover u hu
    obtain ⟨z,az,t,ht,rfl⟩ := cover v hv
    rw [map_mul,flat a aa, one_mul] at fx
    rw [map_mul,flat z az, one_mul] at fy
    exact ih b hb t ht fx fy

end LabuteMildnessAndTameGaloisSystems

end
