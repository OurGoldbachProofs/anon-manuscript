import AlgebraicLifting.GTheorem.MacaulayQuotient

/-! The finite order ideal of standard monomials up to a chosen degree, including the empty word. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.Macaulay

open Finset Module
open scoped Classical

variable {σ K T ι : Type} [Field K]
variable {F N : T → Finset σ} {q : T → ℝ} {a : Option ι → σ → K}
  [Fintype T] [Fintype σ] [Fintype ι] {k l : ℕ}
variable (S : Shell F N q) (hs : Parameters F (params a))

def DivisorClosed (M : Finset (Multiset σ)) : Prop :=
  ∀ ⦃u v : Multiset σ⦄, u ≤ v → v ∈ M → u ∈ M

def level (M : Finset (Multiset σ)) (k : ℕ) :=
  M.filter fun w => w.card = k

def piece (k : ℕ) : Finset (Multiset σ) :=
  let U := {w : Sym σ (k+1) // standard K (element S hs) exponent w}
  (univ : Finset U).image (fun w => w.val.toMultiset)

def family (m : ℕ) := insert (0 : Multiset σ) ((range m).biUnion (piece S hs))

theorem piece_mem {v : Multiset σ} :
    v ∈ piece S hs k ↔ ∃ h : v.card = k+1,
      standard K (element S hs) exponent (Sym.mk v h) := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact ⟨u.val.2,u.property⟩
  rintro ⟨h,hv⟩
  exact mem_image.mpr ⟨⟨Sym.mk v h,hv⟩,mem_univ _,rfl⟩

theorem piece_size (k : ℕ) :
    (piece S hs k).card = finrank K (QuotGrade S hs k) := by
  unfold piece
  dsimp only
  rw [card_image_of_injective _ (by intro u v h; exact Subtype.ext (Sym.ext h)),card_univ]
  exact standard_count K (element S hs) exponent (exponent_injective _) (elements_span S hs k)

theorem family_closed (m : ℕ) : DivisorClosed (family S hs m) := by
  intro u v huv hv
  rw [family,mem_insert] at hv ⊢
  by_cases hu : u = 0
  · exact Or.inl hu
  right
  have hp := Multiset.card_le_card huv
  rcases hv with hv|hv
  · rw [hv,Multiset.card_zero] at hp
    exact (hu (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hp))).elim
  obtain ⟨l,hl,hv⟩ := mem_biUnion.mp hv
  obtain ⟨hc,hs'⟩ := (piece_mem S hs).mp hv
  have hn := mt Multiset.card_eq_zero.mp hu
  let k := u.card - 1
  have hk : u.card = k+1 := by unfold k; omega
  have hkl : k ≤ l := by omega
  refine mem_biUnion.mpr ⟨k,mem_range.mpr (lt_of_le_of_lt hkl (mem_range.mp hl)),
    (piece_mem S hs).mpr ⟨hk,?_⟩⟩
  have he := Multiset.sub_add_cancel huv
  have hw : k + (v-u).card = l := by
    have hh := congrArg Multiset.card he
    rw [Multiset.card_add] at hh
    omega
  exact standard_divisor S hs (v-u) hw (Sym.mk u hk) (by
    rw [show extend (v-u) hw (Sym.mk u hk) = Sym.mk v hc from Sym.ext he]; exact hs')

theorem family_limit (m : ℕ) (v : Multiset σ) (h : v ∈ family S hs m) : v.card ≤ m := by
  rw [family,mem_insert] at h
  rcases h with rfl|h
  · simp
  obtain ⟨l,hl,hv⟩ := mem_biUnion.mp h
  obtain ⟨hc,_⟩ := (piece_mem S hs).mp hv
  rw [hc]
  exact mem_range.mp hl

theorem family_zero (m : ℕ) : 0 ∈ family S hs m := mem_insert_self _ _

omit [Fintype σ] in
theorem zero_level {M : Finset (Multiset σ)} (h : 0 ∈ M) : level M 0 = {0} := by
  ext u
  rw [level,mem_filter,Multiset.card_eq_zero,mem_singleton]
  exact ⟨And.right,fun he => ⟨he.symm ▸ h,he⟩⟩

theorem family_level {m : ℕ} (hk : k < m) :
    level (family S hs m) (k+1) = piece S hs k := by
  ext v
  rw [level,mem_filter,family,mem_insert]
  constructor
  · rintro ⟨h,hc⟩
    rcases h with rfl|h
    · simp at hc
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp h
    obtain ⟨he,_⟩ := (piece_mem S hs).mp hl
    exact (Nat.succ.inj (he.symm.trans hc)) ▸ hl
  intro h
  obtain ⟨hc,_⟩ := (piece_mem S hs).mp h
  exact ⟨Or.inr (mem_biUnion.mpr ⟨k,mem_range.mpr hk,h⟩),hc⟩

end AlgebraicLifting.GTheorem.Macaulay
