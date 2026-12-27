import AlonTarsiAndRotaBasisSystems.AtrParity

/-!
# Short supports and reduced sign classes

A simultaneous relabelling that moves fewer than half the letters cannot
fix a Latin square unless it is the identity. The entire symmetric group
on any such block acts freely, even with the borders and both signs fixed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Support

noncomputable section

theorem free_size {G X : Type*} [Group G] [Fintype G] [Finite X]
    (T : G → X → X) (one : ∀ x, T 1 x = x)
    (mul : ∀ g h x, T (g*h) x = T g (T h x)) (free : ∀ g x, T g x = x → g = 1) :
    Fintype.card G ∣ Nat.card X := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let f (x : X) := Finset.univ.image (fun g : G => T g x)
  have same (g : G) (x : X) : f (T g x) = f x := by
    ext y
    simp only [f, Finset.mem_image, Finset.mem_univ, true_and, ← mul]
    exact ⟨fun ⟨h,he⟩ => ⟨h*g,he⟩,fun ⟨h,he⟩ => ⟨h*g⁻¹,by rw [inv_mul_cancel_right,he]⟩⟩
  have own (x : X) : x ∈ f x := Finset.mem_image.mpr ⟨1,Finset.mem_univ _,one x⟩
  have inj (x : X) : Function.Injective (fun g => T g x) := by
    intro g h he
    exact inv_mul_eq_one.mp (free _ x (by rw [mul,show T h x = T g x from he.symm,
      ← mul, inv_mul_cancel, one]))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.image f)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.dvd_sum fun s hs => ?_
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
  have h : (Finset.univ.filter fun y => f y = f x) = f x := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun e => e ▸ own y, fun hy => ?_⟩
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hy
    exact same g x
  rw [h, show f x = Finset.univ.image (fun g => T g x) from rfl, Finset.card_image_of_injective _ (inj x),Finset.card_univ]

variable {I : Type*} [DecidableEq I] [Fintype I]

abbrev Rows (I : Type*) := I → Equiv.Perm I

def move (g : Equiv.Perm I) (L : Rows I) : Rows I :=
  fun i => g.permCongr (L (g.symm i))

omit [DecidableEq I] [Fintype I] in
theorem move_mul (g h : Equiv.Perm I) (L : Rows I) :
    move (g*h) L = move g (move h L) := by
  funext i
  exact Equiv.ext fun j => rfl

theorem leaves {g : Equiv.Perm I} {L : Rows I} (hl : Latin L)
    (hs : 2 * g.support.card < Fintype.card I) (he : move g L = L) : g = 1 := by
  by_contra hn
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Equiv.Perm.support_eq_empty_iff.mp hn)
  have bound : g.supportᶜ.card ≤ g.support.card := by
    apply Finset.card_le_card_of_injOn (fun i => L i j) _ (hl j).1.injOn
    intro i hi
    have hf : g i = i := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hi)
    have hv : g (L i j) = L i (g j) := by
      have eq := DFunLike.congr_fun (congrFun he (g i)) (g j)
      simpa only [move, Equiv.permCongr_apply, Equiv.symm_apply_apply, hf,
        show g.symm i = i from g.symm_apply_eq.mpr hf.symm] using eq
    apply Equiv.Perm.mem_support.mpr
    rw [hv]
    exact fun h => Equiv.Perm.mem_support.mp hj ((L i).injective h)
  rw [Finset.card_compl] at bound
  omega

def Class (d : I) (a : ℤˣ) (b : ℤ) :=
  {L : Rows I // Latin L ∧ L d = 1 ∧ (∀ i, L i d = i) ∧ polarity L = a ∧ weight L = b}

theorem preserve {d : I} {a : ℤˣ} {b : ℤ} (g : Equiv.Perm I) (hd : g d = d)
    (z : Class d a b) : Latin (move g z.val) ∧ move g z.val d = 1 ∧
      (∀ i, move g z.val i d = i) ∧ polarity (move g z.val) = a ∧ weight (move g z.val) = b := by
  obtain ⟨hl,h0,h1,ha,hb⟩ := z.property
  have hfix : g.symm d = d := g.symm_apply_eq.mpr hd.symm
  let C := fun i => Equiv.ofBijective _ (hl i)
  have hcol (j : I) : (fun i => move g z.val i j) = g.permCongr (C (g.symm j)) := by
    funext i; rfl
  have hp : polarity (move g z.val) = polarity z.val := by
    simp only [polarity, move, Equiv.Perm.sign_permCongr]
    exact Equiv.prod_comp g.symm (fun i => Equiv.Perm.sign (z.val i))
  refine ⟨fun j => by rw [hcol]; exact Equiv.bijective _, ?_, ?_,hp.trans ha, ?_⟩
  · ext i; simp [move,hfix,h0]
  · intro i; simp [move,hfix,h1]
  · refine Eq.trans ?_ hb
    rw [weight,weight,← polarity_val,← polarity_val,hp]
    refine congrArg _ (Fintype.prod_equiv g.symm _ _ fun j => ?_)
    rw [hcol,eps_perm,Equiv.Perm.sign_permCongr]
    exact (eps_perm (C (g.symm j))).symm

/-- Works in both parities and retains both the row sign and total weight. -/
theorem factorial {k : ℕ} (d : I) (a : ℤˣ) (b : ℤ) (h : 2*k < Fintype.card I) :
    k.factorial ∣ Nat.card (Class d a b) := by
  classical
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase d) (n := k)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  let e := Fintype.equivOfCardEq (α := Fin k) (β := ↥s)
    (by rw [Fintype.card_fin, Fintype.card_coe, he])
  let g := Equiv.Perm.extendDomainHom e
  have hd (u : Equiv.Perm (Fin k)) : g u d = d :=
    u.extendDomain_apply_not_subtype e (fun h => Finset.notMem_erase d Finset.univ (hs h))
  let T (u : Equiv.Perm (Fin k)) (x : Class d a b) : Class d a b :=
    ⟨move (g u) x.val,preserve _ (hd u) x⟩
  have hf (u : Equiv.Perm (Fin k)) (x : Class d a b) (hu : T u x = x) : u = 1 := by
    have hu' : (g u).support.card ≤ k := by
      rw [show g u = u.extendDomain e from rfl, Equiv.Perm.card_support_extend_domain]
      exact u.support.card_le_univ.trans_eq (Fintype.card_fin _)
    have hs' := leaves x.property.1 (g := g u) (by omega)
      (congrArg (fun z : Class d a b => z.val) hu)
    apply Equiv.ext
    intro i
    have hh : u.extendDomain e (e i) = (e i).val := by
      change g u _ = _
      rw [hs']; rfl
    rw [Equiv.Perm.extendDomain_apply_image] at hh
    exact e.injective (Subtype.ext hh)
  let : Finite (Class d a b) := by unfold Class; infer_instance
  rw [← Fintype.card_fin k, ← Fintype.card_perm]
  refine free_size T ?_ ?_ hf
  · intro x
    refine Subtype.ext (show move (g 1) x.val = _ from ?_)
    rw [map_one]; rfl
  · intro u v x
    refine Subtype.ext (show move (g (u*v)) x.val = _ from ?_)
    rw [map_mul, move_mul]

theorem two_more (p : ℕ) (a : ℤˣ) (b : ℤ) :
    p.factorial ∣ Nat.card (Class (0 : Fin (2*p + 2)) a b) :=
  factorial _ a b (by rw [Fintype.card_fin]; omega)

theorem orders (a : ℤˣ) (b : ℤ) :
    (12 : ℕ).factorial ∣ Nat.card (Class (0 : Fin 26) a b) ∧
    (16 : ℕ).factorial ∣ Nat.card (Class (0 : Fin 34) a b) :=
  ⟨factorial _ a b (by rw [Fintype.card_fin]; decide),
    factorial _ a b (by rw [Fintype.card_fin]; decide)⟩

end

end Atr.Support
