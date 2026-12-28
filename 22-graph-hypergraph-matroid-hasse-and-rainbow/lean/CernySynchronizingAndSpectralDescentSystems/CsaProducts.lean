import CernySynchronizingAndSpectralDescentSystems.CsaApplications

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {G L : Type} [DecidableEq G]

section
variable [Group G]

def periods (S : Finset G) : Subgroup G where
  carrier := {g | ∀ y, y ∈ S ↔ y*g ∈ S}
  one_mem' := by intro y; simp
  mul_mem' := by
    intro x z hx hz y
    rw [← mul_assoc]
    exact (hx y).trans (hz (y*x))
  inv_mem' := by
    intro x hx y
    simpa using (hx (y*x⁻¹)).symm

theorem right_coset_dvd (H : Subgroup G) [Fintype H] (S : Finset G)
    (hs : H ≤ periods S) : Fintype.card H ∣ S.card := by
  suffices ∀ n, ∀ T : Finset G, T.card = n → H ≤ periods T → Fintype.card H ∣ T.card from
    this _ S rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T ht hi
    by_cases h : T.card = 0
    · rw [h]
      exact dvd_zero _
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    let f : H → G := fun g => x*g.val
    let B := Finset.univ.image f
    have mem (y : G) : y ∈ B ↔ x⁻¹*y ∈ H := by
      rw [show B = Finset.univ.image f from rfl, Finset.mem_image]
      constructor
      · rintro ⟨g,_,rfl⟩
        simp [f]
      · intro hy
        exact ⟨⟨_,hy⟩,Finset.mem_univ _,by simp [f]⟩
    have incl : B ⊆ T := by
      intro y hy
      simpa using (hi ((mem y).mp hy) x).mp hx
    have card : B.card = Fintype.card H := by
      exact (Finset.card_image_of_injective _ (show Function.Injective f from
        fun a b eq => Subtype.ext (mul_left_cancel eq))).trans Finset.card_univ
    have hsmall := Finset.card_lt_card (Finset.sdiff_ssubset incl
      (show B.Nonempty from ⟨x,(mem x).mpr (by simp)⟩))
    have hkeep : H ≤ periods (T \ B) := by
      intro g hg y
      have iffB : y ∈ B ↔ y*g ∈ B := by
        rw [mem,mem,← mul_assoc]
        exact ⟨fun he => H.mul_mem he hg, fun he => by
          simpa using H.mul_mem he (H.inv_mem hg)⟩
      simp only [Finset.mem_sdiff]
      exact and_congr (hi hg y) (not_congr iffB)
    have hv := ih _ (hsmall.trans_eq ht) _ rfl hkeep
    rw [Finset.card_sdiff_of_subset incl] at hv
    have hplus := Nat.dvd_add hv (show Fintype.card H ∣ B.card by rw [card])
    rwa [Nat.sub_add_cancel (Finset.card_le_card incl)] at hplus

end

variable [Fintype G] {A : DFA G L}

theorem total_fibres (A : DFA G L) (w : List L) (T : Finset G) :
    ∑ y ∈ T, (pre A w {y}).card = (pre A w T).card := by
  simp only [pre, Finset.card_filter, Finset.mem_singleton]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => by simp)

theorem sum_congruence {X : Type} {r : ℕ} (s : Finset X) (f g : X → ℕ)
    (h : ∀ x, Nat.ModEq r (f x) (g x)) :
    Nat.ModEq r (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

def pairDefect (A : DFA G L) (b : L) (u v : G) (r : ℕ) : Prop :=
  ∀ y, Nat.ModEq r ((pre A [b] {y}).card + if y = u then 1 else 0)
    (1 + if y = v then 1 else 0)

theorem pair_rigidity (b : L) (u v : G) (r : ℕ) (hr : 2 ≤ r)
    (hb : pairDefect A b u v r) (T : Finset G) (ht : (pre A [b] T).card = T.card) :
    u ∈ T ↔ v ∈ T := by
  have eq := sum_congruence T _ _ hb
  simp only [Finset.sum_add_distrib, total_fibres, ht, Finset.sum_ite_eq', Finset.sum_const,
    smul_eq_mul,mul_one] at eq
  have he := Nat.ModEq.add_left_cancel' T.card eq
  have hsmall (x : G) : (if x ∈ T then 1 else 0) < r := by split <;> omega
  have hsame := he.eq_of_lt_of_lt (hsmall u) (hsmall v)
  simpa using congrArg (fun i : ℕ => i = 1) hsame

theorem pair_group_bound [Group G] (h : IsSynchronizing A)
    (D : ℕ) (hd : 2*D ≤ Fintype.card G)
    (diam : ∀ g : G, ∃ w, List.length w ≤ D ∧ ∀ x, act A w x = g*x)
    (b : L) (u v : G) (huv : u ≠ v) (r : ℕ) (hr : 2 ≤ r)
    (hb : pairDefect A b u v r) : CernyBound A := by
  classical
  obtain ⟨R,eval⟩ := group_routes diam
  let H := Subgroup.zpowers (u⁻¹*v)
  let : Fintype H := Fintype.ofFinite H
  have hn : 2 ≤ Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨u,v,huv⟩
  have htwo : 2 ≤ Fintype.card H := by
    refine Fintype.one_lt_card_iff.mpr ⟨1,⟨u⁻¹*v,Subgroup.mem_zpowers _⟩,?_⟩
    intro eq
    have he : (1 : G) = u⁻¹*v := congrArg Subtype.val eq
    exact huv (by simpa using congrArg (fun z => u*z) he)
  have hn' : Fintype.card H ∣ Fintype.card G := by
    rw [← Finset.card_univ]
    apply right_coset_dvd
    intro g _ x
    simp
  apply paired_bound h hn D (Fintype.card H) hd htwo hn'
  · exact fun S hs hlt => route_extension R h S (by omega) hlt
  intro S _ _ hbad
  by_contra hno
  apply hbad
  apply right_coset_dvd
  apply Subgroup.zpowers_le.mpr
  intro x
  let g := x*u⁻¹
  let T := pre A (R.word g) S
  have hT : T.card = S.card := by
    unfold T pre
    simp only [Finset.card_filter,eval]
    refine Eq.trans (b := ∑ y : G, if y ∈ S then 1 else 0) ?_ (by simp)
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hno' : ¬ ExtendsIn A S ([b].length+D) := by simpa [Nat.add_comm] using hno
  have he := route_rigid R [b] S x hno' g
  rw [pre_append] at he
  have he' := pair_rigidity b u v r hr hb T (he.trans hT.symm)
  simpa [T,mem_pre,eval,g,mul_assoc] using he'

end CernySynchronizingAndSpectralDescentSystems
