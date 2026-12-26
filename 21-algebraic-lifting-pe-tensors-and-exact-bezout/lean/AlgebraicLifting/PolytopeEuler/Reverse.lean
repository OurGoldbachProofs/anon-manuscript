import AlgebraicLifting.PolytopeEuler.Polarity

/-! Reversal of rank from the face anti-isomorphism. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan
namespace PolarPair
attribute [local instance] decV

variable {n : ℕ} {s t a b : Finset (V n)}

theorem Paired.strict (h : Paired s t) (ha : a ∈ (faces s).erase s)
    (hb : b ∈ (faces s).erase s) (hsub : a ⊂ b) : dual t b ⊂ dual t a := by
  refine ⟨dual_anti _ hsub.1, fun he => hsub.2 ?_⟩
  have e := dual_anti s he
  rwa [(h.duality ha).2,(h.duality hb).2] at e

theorem Paired.less (h : Paired s t) (ha : a ∈ (faces s).erase s)
    (hb : b ∈ (faces s).erase s) (hsub : a ⊂ b) : dim (dual t b) < dim (dual t a) :=
  dim_strict h.symm.nonempty (mem_erase.mp (h.duality hb).1).2
    (face_sub (mem_erase.mp (h.duality ha).1).2) (h.strict ha hb hsub)

theorem Paired.rank (h : Paired s t) (hr : Reduced s) (ha : a ∈ (faces s).erase s) :
    dim (dual t a) + dim a = n := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    obtain ⟨ha',haf⟩ := mem_erase.mp ha
    obtain ⟨hu,he⟩ := h.duality ha
    obtain ⟨hu',huf⟩ := mem_erase.mp hu
    have hl := dim_lt h.symm.nonempty huf hu'
    rw [h.symm.size] at hl
    have hn := face_nonempty h.nonempty haf
    by_cases he' : dim a = 0
    · by_contra hne
      obtain ⟨v,hv,hv'⟩ := intervening h.symm.nonempty huf
        (by rw [h.symm.size]; omega)
      obtain ⟨hv,hsub⟩ := mem_cofaces.mp hv
      have hd := h.symm.less hu (mem_erase.mpr ⟨hv',hv⟩) hsub
      rw [he,he'] at hd
      omega
    obtain ⟨x,hx⟩ := hn
    have hm : ({x} : Finset (V n)) ≠ a := fun e => he' (e ▸ dim_singleton x)
    obtain ⟨b,hb,_,hb'⟩ := extends_to_facet (show a.Nonempty from ⟨x,hx⟩) (mem_erase.mpr ⟨hm,hr.face haf _ hx⟩)
    obtain ⟨hbne,hbf⟩ := mem_erase.mp hb
    obtain ⟨hbs,hle⟩ := (face_interval haf).mp hbf
    have hlt : b ⊂ a := ⟨hle,fun h' => hbne (Subset.antisymm hle h')⟩
    have hb₀ : b ∈ (faces s).erase s := mem_erase.mpr
      ⟨fun e => hlt.2 (e.symm ▸ face_sub haf),hbs⟩
    have hi := ih b hlt hb₀
    have hd := h.less hb₀ ha hlt
    by_contra hne
    obtain ⟨hv,hev⟩ := h.duality hb₀
    obtain ⟨hv',hvf⟩ := mem_erase.mp hv
    have hut := (face_interval hvf).mpr ⟨huf,(h.strict hb₀ ha hlt).1⟩
    obtain ⟨w,hw,hw'⟩ := intervening (face_nonempty h.symm.nonempty hvf) hut (by omega)
    obtain ⟨hw,hsub⟩ := mem_cofaces.mp hw
    obtain ⟨hwf,hwle⟩ := (face_interval hvf).mp hw
    have hw₀ : w ∈ (faces t).erase t := mem_erase.mpr
      ⟨fun e => hv' (Subset.antisymm (face_sub hvf) (e ▸ hwle)),hwf⟩
    have he₁ := h.symm.less hu hw₀ hsub
    have he₂ := h.symm.less hw₀ hv ⟨hwle,fun hh => hw' (Subset.antisymm hwle hh)⟩
    rw [he] at he₁
    rw [hev] at he₂
    omega

theorem Paired.layer (h : Paired s t) (hr : Reduced s) {k : ℕ} (hk : k ≤ n)
    (ha : a ∈ PolytopeEuler.layer s k) :
    dual t a ∈ PolytopeEuler.layer t (n-k) ∧ dual s (dual t a) = a := by
  obtain ⟨hf,he⟩ := mem_layer.mp ha
  have hm : a ∈ (faces s).erase s :=
    mem_erase.mpr ⟨fun e => by rw [e,h.size] at he; omega,hf⟩
  have hr' := h.rank hr hm
  obtain ⟨hu,hu'⟩ := h.duality hm
  exact ⟨mem_layer.mpr ⟨(mem_erase.mp hu).2,by omega⟩,hu'⟩

theorem Paired.reverse_f (h : Paired s t) (hr : Reduced s) (ht : Reduced t)
    {k : ℕ} (hk : k ≤ n) : f t k = f s (n-k) := by
  refine card_bij' (fun a _ => dual s a) (fun b _ => dual t b)
    (fun _ ha => (h.symm.layer ht hk ha).1) ?_
    (fun _ ha => (h.symm.layer ht hk ha).2)
    (fun _ hb => (h.layer hr (Nat.sub_le _ _) hb).2)
  intro b hb
  have he := (h.layer hr (Nat.sub_le _ _) hb).1
  rwa [Nat.sub_sub_self hk] at he

theorem Paired.facet_size (h : Paired s t) (hr : Reduced s) (ht : Reduced t)
    {x : V n} (hx : x ∈ s) : (dual t {x}).card = (between s {x} n).card := by
  have hx' := mem_layer.mpr ⟨hr _ hx,dim_singleton _⟩
  have hu := h.layer hr (Nat.zero_le n) hx'
  have huf := (mem_layer.mp hu.1).1
  rw [← vertex_count (face_nonempty h.symm.nonempty huf) (ht.face huf)]
  refine card_bij' (fun a _ => dual s a) (fun b _ => dual t b) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,he⟩ := mem_layer.mp ha
    obtain ⟨haf,hsub⟩ := (face_interval huf).mp ha
    have hb := (h.symm.layer ht (Nat.zero_le n) (mem_layer.mpr ⟨haf,he⟩)).1
    have hi := dual_anti s hsub
    rw [hu.2] at hi
    exact mem_between.mpr ⟨(mem_layer.mp hb).1,(mem_layer.mp hb).2,hi⟩
  · intro b hb
    obtain ⟨hb,he,hsub⟩ := mem_between.mp hb
    have ha := (h.layer hr (le_refl n) (mem_layer.mpr ⟨hb,he⟩)).1
    rw [Nat.sub_self] at ha
    exact mem_layer.mpr ⟨(face_interval huf).mpr
      ⟨(mem_layer.mp ha).1,dual_anti _ hsub⟩,(mem_layer.mp ha).2⟩
  · intro a ha
    obtain ⟨ha,he⟩ := mem_layer.mp ha
    exact (h.symm.layer ht (Nat.zero_le n)
      (mem_layer.mpr ⟨((face_interval huf).mp ha).1,he⟩)).2
  intro b hb
  obtain ⟨hb,he,_⟩ := mem_between.mp hb
  exact (h.layer hr (le_refl n) (mem_layer.mpr ⟨hb,he⟩)).2

end PolarPair

end AlgebraicLifting.PolytopeEuler

