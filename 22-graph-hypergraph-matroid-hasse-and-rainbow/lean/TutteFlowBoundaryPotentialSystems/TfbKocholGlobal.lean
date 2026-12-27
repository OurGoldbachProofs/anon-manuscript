import TutteFlowBoundaryPotentialSystems.TfbKocholSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Kochol

variable {V E : Type} [Fintype E]

theorem extend_mixed (s : V → Bool) (b : Bool) (r : Side s b → Bool)
    (hm : Mixed r) (z : Bool) : Mixed (extendSide s b r z) := by
  obtain ⟨⟨⟨u,hu⟩,hx⟩,⟨⟨v,hv⟩,hy⟩⟩ := hm
  exact ⟨⟨u,by simpa [extendSide,hu] using hx⟩,⟨v,by simpa [extendSide,hv] using hy⟩⟩

theorem cross_size (G : Network V E) (s : V → Bool) : Fintype.card (Cross G s) = cut G s := by
  rw [Fintype.card_subtype, Finset.card_filter, cut]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> grind

variable [Fintype V]

def mass (s : V → Bool) : ℕ := Fintype.card (Side s true)

theorem least_inside (G : Network V E) (h : EdgeConnected G 4) (s : V → Bool)
    (σ : Fin 4 ≃ Cross G s) (least : ∀ q, Mixed q → cut G q = 4 → mass s ≤ mass q) :
    Strong (inside G s true) (term G s σ true) 5 := by
  intro r hr z
  rw [← split_cut]
  let u := extendSide s true r z
  let q := fun v => decide (u v ≠ z)
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hr
  have uq (a : Side s true) : u a.val = r a := by simp [u,extendSide,a.property]
  have hm : Mixed q := by
    cases z
    · exact ⟨⟨x.val,by simp [q,uq,hx]⟩,⟨y.val,by simp [q,uq,hy]⟩⟩
    · exact ⟨⟨y.val,by simp [q,uq,hy]⟩,⟨x.val,by simp [q,uq,hx]⟩⟩
  have less : mass q < mass s := by
    unfold mass Side
    rw [Fintype.card_subtype,Fintype.card_subtype]
    apply Finset.card_lt_card
    constructor
    · intro v hv
      by_contra hn
      have hs : s v ≠ true := by simpa using hn
      simp [q,u,extendSide,hs] at hv
    · intro sub
      have ax := sub (show x.val ∈ Finset.univ.filter (fun v => s v = true) by simp [x.property])
      have ay := sub (show y.val ∈ Finset.univ.filter (fun v => s v = true) by simp [y.property])
      cases z <;> simp [q,uq,hx,hy] at ax ay
  have eq : cut G q = cut G u := by
    apply Finset.sum_congr rfl
    intro e _
    unfold q
    cases z <;> cases u (G.src e) <;> cases u (G.tgt e) <;> decide
  change 5 ≤ cut G u
  rw [← eq]
  have := h q hm.1 hm.2
  have ne : cut G q ≠ 4 := fun a => (not_le_of_gt less) (least q hm a)
  omega

theorem side_sum (s : V → Bool) :
    Fintype.card (Side s false) + mass s = Fintype.card V := by
  unfold mass Side
  rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_filter,Finset.card_filter,
    ← Finset.sum_add_distrib]
  have h : ∀ b : Bool, (if b = false then 1 else 0) + (if b = true then 1 else 0) = 1 := by decide
  simp [h]

variable [DecidableEq V]

theorem singleton_ports (G : Network V E) (h : Fintype.card V ≤ 1)
    (t : Fin 4 → V) (p : Fin 4 → ZMod 3) (hp : ∑ j, p j = 0) : ExtFour G t p := by
  have ss := Fintype.card_le_one_iff_subsingleton.mp h
  refine ⟨fun _ => 1,fun _ => one_ne_zero,fun v => ?_⟩
  have ss' (x : V) : x = v := ss.elim x v
  simp [boundary_apply,point,fun e => ss' (G.src e),fun e => ss' (G.tgt e),fun j => ss' (t j),hp]

theorem four_of_five_aux (five : FiveFlow) (n : ℕ) :
    ∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F] (H : Network W F),
      Fintype.card W ≤ n → EdgeConnected H 4 → HasFlow H (ZMod 3) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W F _ _ _ H size h
    by_cases big : EdgeConnected H 5
    · exact five _ _ _ big
    unfold EdgeConnected at big
    push Not at big
    obtain ⟨q,hq,hq',lt⟩ := big
    let C := Finset.univ.filter (fun u : W → Bool => Mixed u ∧ cut H u = 4)
    have mem (u : W → Bool) : u ∈ C ↔ Mixed u ∧ cut H u = 4 := by simp [C]
    have := h q hq hq'
    obtain ⟨s,hs,best⟩ := Finset.exists_min_image C mass
      ⟨q,(mem q).mpr ⟨⟨hq,hq'⟩,by omega⟩⟩
    obtain ⟨hm,eq⟩ := (mem s).mp hs
    let σ : Fin 4 ≃ Cross H s :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin,cross_size,eq])
    have left := least_inside H h s σ (fun u hu he => best u ((mem u).mpr ⟨hu,he⟩))
    have right : Strong (inside H s false) (term H s σ false) 4 := by
      intro r hr z
      rw [← split_cut]
      have m := extend_mixed s false r hr z
      exact h _ m.1 m.2
    have sum := side_sum s
    have mp : 0 < mass s := by
      obtain ⟨v,hv⟩ := hm.1
      exact Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
    have ex : ∃ p : Fin 4 → ZMod 3, (∀ i, p i ≠ 0) ∧ (∑ i, p i) = 0 ∧
        ExtFour (inside H s false) (term H s σ false) p := by
      by_cases small : mass s ≤ 1
      · apply reduced_ports _ _ right
        exact fun J hj => ih (Fintype.card (Side s false)) (by omega) _ _ J le_rfl hj
      apply fourth_ports
      apply ih (Fintype.card (Option (Side s false))) (by rw [Fintype.card_option]; omega)
        _ _ _ le_rfl
      exact fourth_strong _ _ right
    obtain ⟨p,np,hp,r⟩ := ex
    apply combine H s σ p np _ r
    exact four_extension five _ _ left _ (fun i => neg_ne_zero.mpr (np i)) (by simp [hp])

theorem four_of_five (five : FiveFlow) (G : Network V E) (h : EdgeConnected G 4) :
    HasFlow G (ZMod 3) := four_of_five_aux five _ _ _ G le_rfl h

theorem equivalence :
    (∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F]
      (G : Network W F), EdgeConnected G 4 → HasFlow G (ZMod 3)) ↔ FiveFlow :=
  ⟨fun h _ _ _ _ _ G => flow_four_to_five h G,
   fun h _ _ _ _ _ G => four_of_five h G⟩


end Tfb.Kochol
