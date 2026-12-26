import NonSplitAllGenusTwist.Transition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Governing
open LinearMap Module
variable {G B V : Type} [Group G] [Group B] [AddCommGroup V] [Module F V]

def Cross (π : G →* B) (ρ : B →* (V ≃ₗ[F] V)) (z : G → V) :=
  ∀ x y, z (x*y) = z x + ρ (π x) (z y)

def Vanishes (ρ : B →* (V ≃ₗ[F] V)) :=
  ∀ f : B → V, (∀ x y, f (x*y) = f x + ρ x (f y)) →
    ∃ v, ∀ x, f x = ρ x v - v

def NontrivialClass (π : G →* B) (ρ : B →* (V ≃ₗ[F] V)) (z : G → V) :=
  ¬ ∃ v, ∀ x, z x = ρ (π x) v - v

def SimpleAction (ρ : B →* (V ≃ₗ[F] V)) :=
  ∀ W : Submodule F V, (∀ b, ∀ x ∈ W, ρ b x ∈ W) → W = ⊥ ∨ W = ⊤

variable (π : G →* B) (ρ : B →* (V ≃ₗ[F] V)) (z : G → V)

theorem on_kernel (h : Cross π ρ z) (n y : G) (hn : π n = 1) :
    z (n*y) = z n + z y := by rw [h,hn,map_one]; rfl

theorem detects (onto : Function.Surjective π) (h : Cross π ρ z) (hv : Vanishes ρ)
    (hc : NontrivialClass π ρ z) : ∃ n, π n = 1 ∧ z n ≠ 0 := by
  by_contra! hz
  choose s hs using onto
  have desc (x : G) : z (s (π x)) = z x := by
    have e : π (x * (s (π x))⁻¹) = 1 := by rw [map_mul,map_inv,hs,mul_inv_cancel]
    have t := on_kernel π ρ z h _ (s (π x)) e
    rw [inv_mul_cancel_right,hz _ e,zero_add] at t
    exact t.symm
  obtain ⟨v,hv'⟩ := hv (fun b => z (s b)) (by
    intro x y
    have t := desc (s x*s y)
    rw [map_mul,hs,hs,h,hs] at t
    exact t)
  exact hc ⟨v,fun x => (desc x).symm.trans (hv' _)⟩

def image (h : Cross π ρ z) : Submodule F V where
  carrier := {v | ∃ n, π n = 1 ∧ z n = v}
  zero_mem' := by
    have e := on_kernel π ρ z h 1 1 (map_one π)
    rw [one_mul] at e
    exact ⟨1,map_one π,by exact add_eq_right.mp e.symm⟩
  add_mem' := by
    rintro _ _ ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨n*m,by rw [map_mul,hn,hm,one_mul],on_kernel π ρ z h _ _ hn⟩
  smul_mem' := by
    rintro c _ ⟨n,hn,rfl⟩
    rcases (by decide : ∀ x : F, x = 0 ∨ x = 1) c with rfl | rfl
    · rw [zero_smul]
      have e := on_kernel π ρ z h 1 1 (map_one π)
      rw [one_mul] at e
      exact ⟨1,map_one π,add_eq_right.mp e.symm⟩
    rw [one_smul]
    exact ⟨n,hn,rfl⟩

theorem surjects (onto : Function.Surjective π) (h : Cross π ρ z) (hv : Vanishes ρ)
    (hc : NontrivialClass π ρ z) (irr : SimpleAction ρ) (v : V) :
    ∃ n, π n = 1 ∧ z n = v := by
  have inv : ∀ b, ∀ x ∈ image π ρ z h, ρ b x ∈ image π ρ z h := by
    rintro b _ ⟨n,hn,rfl⟩
    obtain ⟨s,rfl⟩ := onto b
    have he : π (s*n*s⁻¹) = 1 := by rw [map_mul,map_mul,map_inv,hn,mul_one,mul_inv_cancel]
    refine ⟨_, he, ?_⟩
    have t := on_kernel π ρ z h _ s he
    rw [inv_mul_cancel_right,h] at t
    exact (add_left_cancel (t.trans (add_comm _ _))).symm
  rcases irr _ inv with hb | ht
  · obtain ⟨n,hn,hz⟩ := detects π ρ z onto h hv hc
    have hm : z n ∈ image π ρ z h := ⟨n,hn,rfl⟩
    rw [hb] at hm
    exact (hz hm).elim
  exact (show v ∈ image π ρ z h by rw [ht]; trivial)

theorem prescribe (onto : Function.Surjective π) (h : Cross π ρ z) (hv : Vanishes ρ)
    (hc : NontrivialClass π ρ z) (irr : SimpleAction ρ) (b : B) (v : V) :
    ∃ x, π x = b ∧ z x = v := by
  obtain ⟨s,rfl⟩ := onto b
  obtain ⟨n,hn,he⟩ := surjects π ρ z onto h hv hc irr (v-z s)
  exact ⟨n*s,by rw [map_mul,hn,one_mul],by rw [on_kernel π ρ z h _ _ hn,he,sub_add_cancel]⟩

theorem step (onto : Function.Surjective π) (h : Cross π ρ z) (hv : Vanishes ρ)
    (hc : NontrivialClass π ρ z) (irr : SimpleAction ρ)
    (b : B) (zeroCoinvariant : V → Prop) (pos : ∃ v, ¬ zeroCoinvariant v)
    (s : ℕ) (t r : G → ℕ)
    (pt : ∀ x, π x = b → PT.Law s (t x) 1 (r x))
    (readout : ∀ x, π x = b → r x = 0 → zeroCoinvariant (z x)) :
    ∃ x, π x = b ∧ t x + 1 = s := by
  obtain ⟨v,hv'⟩ := pos
  obtain ⟨x,hx,he⟩ := prescribe π ρ z onto h hv hc irr b v
  refine ⟨x,hx,(PT.dichotomy (pt x hx)).2.mpr (Nat.pos_of_ne_zero fun hz => hv' ?_)⟩
  rw [← he]
  exact readout x hx hz

lemma two_values {u v a : V} (hu : u ≠ 0) (hne : v ≠ u)
    (ha : a ≠ 0 → a = v) (hb : u+a ≠ 0 → u+a = v) : False := by
  by_cases h : a = 0
  · rw [h,add_zero] at hb
    exact hne (hb hu).symm
  rw [ha h] at hb
  have hn : u+v ≠ 0 := fun e => hne (add_left_cancel (e.trans (show u + u = 0 by
    simpa [add_smul] using (congrArg (fun a : F => a • u) (CharTwo.add_self_eq_zero (1:F)))).symm))
  exact hu (add_eq_right.mp (hb hn))

/-- The two-class argument also works when the commutant is larger than the prime field. -/
theorem pair (y : G → V) (hz : Cross π ρ z) (hy : Cross π ρ y)
    (sz : ∀ v, ∃ n, π n = 1 ∧ z n = v)
    (sy : ∀ v, ∃ n, π n = 1 ∧ y n = v)
    (diff : ∃ n, π n = 1 ∧ z n ≠ y n)
    (room : ∀ u : V, ∃ v, v ≠ 0 ∧ v ≠ u) :
    ∃ n, π n = 1 ∧ z n ≠ 0 ∧ y n ≠ 0 ∧ z n ≠ y n := by
  by_contra! he
  obtain ⟨n,hn,hne⟩ := diff
  by_cases hx : z n = 0
  · obtain ⟨v,hv,hv'⟩ := room (y n)
    obtain ⟨m,hm,hm'⟩ := sz v
    have h1 := he m hm
    have h2 := he (n*m) (by rw [map_mul,hn,hm,one_mul])
    rw [on_kernel π ρ z hz _ _ hn,on_kernel π ρ y hy _ _ hn,hx,zero_add,hm'] at h2
    rw [hm'] at h1
    specialize h1 hv
    specialize h2 hv
    exact two_values (fun e => hne (hx.trans e.symm)) hv' (fun h => (h1 h).symm) (fun h => (h2 h).symm)
  have hy0 : y n = 0 := by by_contra h; exact hne (he _ hn hx h)
  obtain ⟨v,hv,hv'⟩ := room (z n)
  obtain ⟨m,hm,hm'⟩ := sy v
  have h1 := he m hm
  have h2 := he (n*m) (by rw [map_mul,hn,hm,one_mul])
  rw [on_kernel π ρ z hz _ _ hn,on_kernel π ρ y hy _ _ hn,hy0,zero_add,hm'] at h2
  rw [hm'] at h1
  exact two_values hx hv' (fun h => h1 h hv) (fun h => h2 h hv)

theorem elliptic (y : G → V) (onto : Function.Surjective π) (hv : Vanishes ρ)
    (irr : SimpleAction ρ) (hz : Cross π ρ z) (hy : Cross π ρ y)
    (cz : NontrivialClass π ρ z) (cy : NontrivialClass π ρ y)
    (cd : NontrivialClass π ρ (z-y)) (room : ∀ u : V, ∃ v, v ≠ 0 ∧ v ≠ u)
    (s : ℕ) (t r : G → ℕ) (pt : ∀ x, π x = 1 → PT.Law s (t x) 2 (r x))
    (rank : ∀ x, π x = 1 → z x ≠ 0 → y x ≠ 0 → z x ≠ y x → r x = 2) :
    ∃ x, π x = 1 ∧ t x + 2 = s := by
  have hd : Cross π ρ (z-y) := by
    intro a b
    simp only [Pi.sub_apply,hz a b,hy a b,map_sub]
    abel
  obtain ⟨n,hn,hn'⟩ := detects π ρ (z-y) onto hd hv cd
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := pair π ρ z y hz hy
    (surjects π ρ z onto hz hv cz irr) (surjects π ρ y onto hy hv cy irr)
    ⟨n,hn,sub_ne_zero.mp hn'⟩ room
  have ht := pt x hx
  rw [rank _ hx h₁ h₂ h₃] at ht
  exact ⟨x,hx,PT.full ht⟩
end NonSplitAllGenusTwist.Governing
