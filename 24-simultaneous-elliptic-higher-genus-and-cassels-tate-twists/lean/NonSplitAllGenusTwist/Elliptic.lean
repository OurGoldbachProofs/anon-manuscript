import NonSplitAllGenusTwist.Governing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Governing
open LinearMap Module
variable {B V : Type} [Group B] [AddCommGroup V] [Module F V]
  (ρ : B →* (V ≃ₗ[F] V))

theorem coboundary (v : V) (x y : B) :
    ρ (x*y) v - v = (ρ x v - v) + ρ x (ρ y v - v) := by
  rw [map_mul,map_sub]
  change ρ x (ρ y v) - v = _
  abel

/-- A normal three-cycle acting without fixed vectors suffices, even
after adjoining a multiquadratic tag field. -/
theorem three [FiniteDimensional F V] (c : B)
    (fix : ∀ x, ρ c x = x → x = 0)
    (normal : ∀ b : B, c*b = b*c ∨ c*b = b*(c*c)) : Vanishes ρ := by
  intro z hz
  let T := (ρ c).toLinearMap - LinearMap.id
  have hinj : Function.Injective T := by
    rw [← ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    exact fix x (sub_eq_zero.mp (mem_ker.mp hx))
  obtain ⟨v,he⟩ := LinearMap.surjective_of_injective hinj (z c)
  let f := fun b => z b - (ρ b v - v)
  have hf (x y : B) : f (x*y) = f x + ρ x (f y) := by
    unfold f
    rw [hz,coboundary]
    simp only [map_sub]
    abel
  have hc : f c = 0 := sub_eq_zero.mpr he.symm
  have hcc : f (c*c) = 0 := by rw [hf,hc,map_zero,add_zero]
  refine ⟨v,fun b => sub_eq_zero.mp (show f b = 0 from fix (f b) ?_)⟩
  have h : ρ c (f b) = f (c*b) := by rw [hf,hc,zero_add]
  rw [h]
  rcases normal b with e | e
  · rw [e,hf,hc,map_zero,add_zero]
  rw [e,hf,hcc,map_zero,add_zero]

theorem simple_of_transitive
    (act : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ b, ρ b x = y) : SimpleAction ρ := by
  intro W h
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  rw [Submodule.eq_bot_iff] at hb
  push Not at hb
  obtain ⟨x,hx,hn⟩ := hb
  apply Submodule.eq_top_iff'.mpr
  intro y
  by_cases hy : y = 0
  · rw [hy]; exact W.zero_mem
  obtain ⟨b,rfl⟩ := act x y hn hy
  exact h b x hx

theorem plane [FiniteDimensional F V] (dim : finrank F V = 2)
    (W : Submodule F V) {u v : V} (hu : u ∈ W) (hv : v ∈ W)
    (nu : u ≠ 0) (nv : v ≠ 0) (hne : u ≠ v) : finrank F W = 2 := by
  have hi := W.finrank_le
  have hpos : finrank F W ≠ 0 := by
    intro h
    rw [Submodule.finrank_eq_zero] at h
    rw [h] at hu
    exact nu hu
  by_contra ne
  have one : finrank F W = 1 := by omega
  let x : W := ⟨u,hu⟩
  have hx : x ≠ 0 := fun e => nu (congrArg Subtype.val e)
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one one hx (⟨v,hv⟩ : W)
  have he : a • u = v := congrArg Subtype.val ha
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) a with rfl | rfl
  · rw [zero_smul] at he
    exact nv he.symm
  rw [one_smul] at he
  exact hne he

variable {G : Type} [Group G] (π : G →* B)

theorem elliptic_drop [FiniteDimensional F V] [Nontrivial V] (dim : finrank F V = 2)
    (onto : Function.Surjective π) (c : B) (fix : ∀ x, ρ c x = x → x = 0)
    (normal : ∀ b : B, c*b = b*c ∨ c*b = b*(c*c))
    (act : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ b, ρ b x = y)
    (z y : G → V) (hz : Cross π ρ z) (hy : Cross π ρ y)
    (cz : NontrivialClass π ρ z) (cy : NontrivialClass π ρ y)
    (cd : NontrivialClass π ρ (z-y))
    (s : ℕ) (t : G → ℕ) (W : G → Submodule F V)
    (pt : ∀ x, π x = 1 → PT.Law s (t x) 2 (finrank F (W x)))
    (mem : ∀ x, π x = 1 → z x ∈ W x ∧ y x ∈ W x) :
    ∃ x, π x = 1 ∧ t x + 2 = s := by
  have room (u : V) : ∃ v, v ≠ 0 ∧ v ≠ u := by
    by_cases hu : u = 0
    · obtain ⟨v,hv⟩ := exists_ne (0:V)
      exact ⟨v,hv,hu.symm ▸ hv⟩
    exact ⟨ρ c u,(map_ne_zero_iff _ (ρ c).injective).mpr hu,fun e => hu (fix u e)⟩
  apply elliptic π ρ z y onto (three ρ c fix normal) (simple_of_transitive ρ act)
    hz hy cz cy cd room s t (fun x => finrank F (W x)) pt
  exact fun x hx => plane dim _ (mem x hx).1 (mem x hx).2

theorem conjugate (z : G → V) (hz : Cross π ρ z) (x y : G) :
    z (y*x*y⁻¹) = ρ (π y) (z x) - (ρ (π (y*x*y⁻¹)) (z y) - z y) := by
  have h := hz (y*x*y⁻¹) y
  rw [inv_mul_cancel_right,hz] at h
  rw [← sub_eq_iff_eq_add.mpr h]
  abel

theorem central (z : G → V) (hz : Cross π ρ z) (onto : Function.Surjective π)
    (fix : ∀ v, (∀ b, ρ b v = v) → v = 0)
    (comm : ∀ n, π n = 1 → ∀ x, x*n = n*x) (n : G) (hn : π n = 1) : z n = 0 := by
  apply fix
  intro b
  obtain ⟨x,rfl⟩ := onto b
  have he := hz x n
  rw [comm _ hn,on_kernel π ρ z hz _ _ hn,add_comm (z n)] at he
  exact (add_left_cancel he).symm
end NonSplitAllGenusTwist.Governing
