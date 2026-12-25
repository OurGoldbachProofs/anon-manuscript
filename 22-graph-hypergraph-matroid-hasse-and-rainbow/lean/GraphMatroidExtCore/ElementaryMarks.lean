import GraphMatroidExtCore.PlaneQuota

namespace GraphMatroidExt
open IncidenceAlgebra Finset Subgroup
open scoped Classical

theorem joinCancellation {α : Type*} [Lattice α] [OrderBot α] [LocallyFiniteOrder α]
    [Fintype α] (Z H : α) (hz : Z ≠ ⊥) :
    (∑ L : α, if L ⊔ Z = H then mu ℤ ⊥ L else 0) = 0 := by
  let f (K : α) := ∑ L : α, if L ⊔ Z = K then mu ℤ ⊥ L else 0
  have van (Y : α) : (0 : ℤ) = ∑ K ∈ Iic Y, f K := by
    unfold f
    rw [sum_comm]
    simp_rw [sum_ite_eq (Iic Y) _ (fun _ => _), mem_Iic,sup_le_iff]
    by_cases h : Z ≤ Y
    · have hn : ⊥ ≠ Y := fun e => hz (bot_unique (e.symm ▸ h))
      have hy := sum_Icc_mu_right (𝕜 := ℤ) (⊥ : α) Y
      rw [Icc_bot,ite_eq_right hn] at hy
      have e : univ.filter (fun L => L ≤ Y) = Iic Y := by ext; simp
      simp only [h, and_true]
      rw [← sum_filter,e,hy]
    · simp [h]
  have he := moebius_inversion_bot f (fun _ => 0) van H
  simpa only [mul_zero,sum_const_zero] using he

noncomputable local instance elF (G : Type*) [Group G] [Finite G] :
    Fintype (Subgroup G) := Fintype.ofFinite _
noncomputable local instance elL (G : Type*) [Group G] [Finite G] :
    LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

def elementary (p : ℕ) (H : Subgroup G) :=
  H ≤ centralizer (H : Set G) ∧ ∀ x ∈ H, x ^ p = 1

omit [Finite G] in
theorem centralJoin (L Z H : Subgroup G) (h : L ⊔ Z = H)
    (hel : elementary p L) (hz : Z ≤ centralizer (H : Set G))
    (exp : ∀ x ∈ Z, x ^ p = 1) : elementary p H := by
  have l : L ≤ H := h ▸ le_sup_left
  have c : H ≤ centralizer (H : Set G) := by
    have hh : H ≤ centralizer (L : Set G) := by
      rw [← h]
      exact sup_le hel.1 (hz.trans (centralizer_le l))
    exact le_trans (le_of_eq h.symm) (sup_le (le_centralizer_iff.mpr hh) hz)
  let P : Subgroup G := {
    carrier := {x | x ∈ H ∧ x ^ p = 1}
    one_mem' := ⟨H.one_mem,one_pow _⟩
    mul_mem' := by
      rintro x y ⟨hx,h1⟩ ⟨hy,h2⟩
      have cm : Commute x y := mem_centralizer_iff.mp (c hy) x hx
      exact ⟨H.mul_mem hx hy,by rw [cm.mul_pow,h1,h2,one_mul]⟩
    inv_mem' := by
      rintro x ⟨hx,h1⟩
      exact ⟨H.inv_mem hx,by rw [inv_pow,h1,inv_one]⟩ }
  have z : Z ≤ H := h ▸ le_sup_right
  have hP : H ≤ P := by
    rw [← h]
    exact sup_le (fun x hx => ⟨l hx,hel.2 x hx⟩) (fun x hx => ⟨z hx,exp x hx⟩)
  exact ⟨c,fun _ hx => (hP hx).2⟩

theorem elementarySupport (hp : p.Prime) (hg : IsPGroup p G) (H : Subgroup G)
    (hne : mu ℤ ⊥ H ≠ 0) : elementary p H := by
  have _ : Fact p.Prime := ⟨hp⟩
  induction H using (measure (fun L : Subgroup G => Nat.card L)).wf.induction with
  | h H ih =>
    by_cases hb : H = ⊥
    · subst H
      exact ⟨bot_le,by simp⟩
    let _ : Nontrivial H := (nontrivial_iff_ne_bot H).mpr hb
    have hH := hg.to_subgroup H
    let _ := hH.center_nontrivial
    have hd := (hH.to_subgroup (center H)).card_eq_or_dvd.resolve_left
      (ne_of_gt Finite.one_lt_card)
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p hd
    let z : G := a.val.val
    let Z := zpowers z
    have hZ : Nat.card Z = p := by
      rw [Nat.card_zpowers,Subgroup.orderOf_coe a.val,Subgroup.orderOf_coe a,ha]
    have hz : Z ≠ ⊥ := fun e => hp.ne_one (hZ.symm.trans (card_eq_one.mpr e))
    have zl : Z ≤ H := zpowers_le.mpr a.val.property
    have zc : Z ≤ centralizer (H : Set G) := by
      apply zpowers_le.mpr
      apply mem_centralizer_iff.mpr
      exact fun x hx => congrArg Subtype.val (mem_center_iff.mp a.property ⟨x,hx⟩)
    have ze (x : G) (hx : x ∈ Z) : x ^ p = 1 := by
      rw [← hZ, ← orderOf_dvd_iff_pow_eq_one, Subgroup.orderOf_coe (⟨x,hx⟩ : Z)]
      exact orderOf_dvd_natCard _
    have e := joinCancellation Z H hz
    by_contra bad
    rw [sum_eq_single_of_mem H (mem_univ H), ite_eq_left (sup_eq_left.mpr zl)] at e
    · exact hne e
    intro L _ ne
    split
    next eq =>
      have ls : L ≤ H := eq ▸ le_sup_left
      have lt : Nat.card L < Nat.card H := lt_of_not_ge
        (fun h => ne (Subgroup.eq_of_le_of_card_ge ls h))
      by_contra nz
      exact bad (centralJoin L Z H eq (ih L lt nz) zc ze)
    next => rfl

attribute [local instance] packF

theorem elementaryQuota {V E : Type*} [Fintype E] [MulAction G E]
    (hp : p.Prime) (hg : IsPGroup p G) (B : V → E → ℕ) (ok : V → ℕ → Prop)
    (stable : ∀ (g : G) y, fits B ok y → fits B ok (fun e => y (g • e))) :
    ∃ k : ℕ, (Nat.card (Sel B ok) : ℤ) +
      (∑ H ∈ (univ.erase (⊥ : Subgroup G)).filter (elementary p), mu ℤ ⊥ H *
        (Nat.card (Sel (contracted B H) ok) : ℤ)) = Nat.card G * (k : ℤ) := by
  obtain ⟨k,hk⟩ := quotaLattice B ok stable
  refine ⟨k,?_⟩
  rw [sum_filter]
  refine Eq.trans (congrArg (fun y : ℤ => (Nat.card (Sel B ok) : ℤ) + y)
    (sum_congr rfl ?_)) hk
  intro H _
  by_cases h : elementary p H
  · rw [ite_eq_left h]
  · have hz := not_ne_iff.mp (mt (elementarySupport hp hg H) h)
    rw [ite_eq_right h,hz,zero_mul]

end GraphMatroidExt
