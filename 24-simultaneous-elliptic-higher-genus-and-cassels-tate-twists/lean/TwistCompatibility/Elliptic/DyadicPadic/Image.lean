import TwistCompatibility.Elliptic.DyadicPadic.Pairing

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (Distinct)
open Module

local notation "F" => ZMod 2
abbrev Plane := Cl2 × Cl2

def form : LinearMap.BilinForm F Plane :=
  LinearMap.mk₂ F (fun x y => cross x.1 x.2 y.1 y.2)
    (by intros; simp [cross,hilbert2]; ring)
    (by intros; simp [cross,hilbert2]; ring)
    (by intros; simp [cross,hilbert2]; ring)
    (by intros; simp [cross,hilbert2]; ring)

theorem form_eval (x y : Plane) : form x y = cross x.1 x.2 y.1 y.2 := rfl

theorem nondegenerate : form.Nondegenerate := by
  have h : ∀ x : Plane, (∀ y : Plane, cross x.1 x.2 y.1 y.2 = 0) → x = 0 := by
    decide +kernel
  refine ⟨h,fun x hx => h x fun y => ?_⟩
  rw [cross,symm _ y.2,symm _ y.1,add_comm]
  exact hx y

theorem alternating : form.IsAlt := by
  intro x
  rw [form_eval,cross,symm _ x.2,CharTwo.add_self_eq_zero]

variable {h k : ℚ_[2]} {a b c : Cl2}

theorem third (ht : a+b+c = 0) : c = a+b := add_left_cancel (ht.trans (twice (a+b)).symm)

def image (s : Distinct h k) : Submodule F Plane where
  carrier := {x | Hit h k x.1 x.2 (x.1+x.2)}
  zero_mem' := by
    change Hit h k 0 0 (0+0)
    rw [zero_add]
    exact zero_hit _ _
  add_mem' := by
    intro u v hu hv
    change Hit h k (u.1+v.1) (u.2+v.2) (u.1+v.1+(u.2+v.2))
    rw [add_add_add_comm]
    exact add_hit s hu hv
  smul_mem' := by
    intro t u hu
    rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) t with rfl|rfl
    · rw [zero_smul]
      change Hit h k 0 0 (0+0)
      rw [zero_add]
      exact zero_hit _ _
    · rwa [one_smul]

theorem hit_image (s : Distinct h k) :
    Hit h k a b c ↔ a+b+c = 0 ∧ (a,b) ∈ image s := by
  constructor
  · intro hm
    have h0 := trace_zero hm
    exact ⟨h0,show Hit h k a b (a+b) from third h0 ▸ hm⟩
  rintro ⟨ht,hv⟩
  rw [third ht]
  exact hv

theorem isotropic (s : Distinct h k) : image s ≤ form.orthogonal (image s) := by
  intro x hx y hy
  exact orthogonal s (c := y.1+y.2) (j := x.1+x.2) hy hx

theorem dim_plane : finrank F Plane = 6 := by
  simp [Plane,Cl2,Module.finrank_prod]

theorem dim_le (s : Distinct h k) : finrank F (image s) ≤ 3 := by
  have ht := Submodule.finrank_mono (isotropic s)
  rw [LinearMap.BilinForm.finrank_orthogonal nondegenerate,dim_plane] at ht
  omega

def packed (x : Plane) := pack x.1 x.2

theorem packed_injective : Function.Injective packed := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := pack_inj x.1 x.2 y.1 y.2 he
  exact Prod.ext h₁ h₂

def codes (s : Distinct h k) : Set ℕ := packed '' (image s : Set Plane)

theorem codes_size (s : Distinct h k) : (codes s).ncard = 2 ^ finrank F (image s) := by
  rw [codes,Set.ncard_image_of_injective _ packed_injective,← Nat.card_coe_set_eq]
  change Nat.card (image s) = _
  rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_eq_fintype_card,ZMod.card]

theorem codes_le (s : Distinct h k) : (codes s).ncard ≤ 8 := by
  rw [codes_size]
  exact Nat.pow_le_pow_right (by decide) (dim_le s)

theorem codes_iff (s : Distinct h k) : pack a b ∈ codes s ↔ (a,b) ∈ image s := by
  refine ⟨?_,fun ha => ⟨(a,b),ha,rfl⟩⟩
  rintro ⟨x,hx,he⟩
  have ht : x = (a,b) := packed_injective he
  exact ht ▸ hx

theorem pack_hit (s : Distinct h k) (m : Hit h k a b c) : pack a b ∈ codes s :=
  (codes_iff s).mpr ((hit_image s).mp m).2

theorem xor_mem (s : Distinct h k) {m n : ℕ} (hm : m ∈ codes s) (hn : n ∈ codes s) :
    m ^^^ n ∈ codes s := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := hm
  obtain ⟨⟨f,g⟩,hf,rfl⟩ := hn
  exact ⟨(a,b)+(f,g),(image s).add_mem ha hf,pack_add _ _ _ _⟩

theorem fold_mem (s : Distinct h k) (l : List ℕ) (hl : ∀ z ∈ l, z ∈ codes s) :
    ∀ z ∈ l.foldr Boundary.adjoin [0], z ∈ codes s := by
  induction l with
  | nil =>
    simp only [List.foldr_nil,List.mem_singleton]
    rintro _ rfl
    exact ⟨0,(image s).zero_mem,rfl⟩
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hs := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rw [List.foldr_cons,Boundary.adjoin]
    split
    · exact hs
    intro z hz
    rcases List.mem_append.mp hz with hb|hb
    · exact hs z hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact xor_mem s (hs y hy) ha

end TwistCompatibility.Elliptic.DyadicPadic
