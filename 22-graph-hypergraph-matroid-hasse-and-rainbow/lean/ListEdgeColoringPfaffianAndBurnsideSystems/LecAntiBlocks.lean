import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m : ℕ}

/-- A permutation of the m pairs and an independent reordering within each pair. -/
abbrev Blocks (m : ℕ) := Equiv.Perm (Fin m) × (Fin m → Equiv.Perm Bool)

def permute (q : Blocks m) : Equiv.Perm (I m) :=
  (Equiv.prodCongrRight q.2).trans (Equiv.prodCongrLeft (fun _ : Bool => q.1))

theorem permute_apply (q : Blocks m) (a : Fin m) (b : Bool) :
    permute q (a,b) = (q.1 a, q.2 a b) := rfl

theorem permute_inj : Function.Injective (permute (m := m)) := by
  intro q r he
  apply Prod.ext
  · exact Equiv.ext fun a => congrArg (fun u : Equiv.Perm (I m) => (u (a, false)).1) he
  funext a
  exact Equiv.ext fun b => congrArg (fun u : Equiv.Perm (I m) => (u (a, b)).2) he

theorem permute_range (u : Equiv.Perm (I m))
    (h : ∀ a : Fin m, (u (a, false)).1 = (u (a, true)).1) :
    ∃ q, permute q = u := by
  let t := fun a : Fin m => (u (a, false)).1
  let r := fun (a : Fin m) (b : Bool) => (u (a, b)).2
  have ht (a : Fin m) (b : Bool) : t a = (u (a, b)).1 := by
    cases b
    · rfl
    exact h a
  have hs : Function.Surjective t := by
    intro x
    obtain ⟨⟨a, b⟩, ha⟩ := u.surjective (x, false)
    exact ⟨a, (ht a b).trans (congrArg Prod.fst ha)⟩
  have hi (a : Fin m) : Function.Injective (r a) := by
    intro b c hbc
    have he := u.injective (Prod.ext ((ht a b).symm.trans (ht a c)) hbc)
    exact congrArg Prod.snd he
  let τ := Equiv.ofBijective t (Finite.surjective_iff_bijective.mp hs)
  let τ' := fun a => Equiv.ofBijective (r a) (Finite.injective_iff_bijective.mp (hi a))
  refine ⟨(τ, τ'), ?_⟩
  apply Equiv.ext
  rintro ⟨a, b⟩
  exact Prod.ext (ht a b) rfl

def encode (d : I m ≃ Fin (2 * m)) (q : Blocks m) : Equiv.Perm (I m) :=
  (permute q).trans (anchor d)

theorem encode_apply (d : I m ≃ Fin (2 * m)) (q : Blocks m) (a : Fin m) (b : Bool) :
    d (encode d q (a, b)) = mirror m (q.1 a, q.2 a b) :=
  anchor_place _ _

theorem encode_inj (d : I m ≃ Fin (2 * m)) : Function.Injective (encode d) := by
  intro q r h
  apply permute_inj
  apply Equiv.ext
  intro i
  exact (anchor d).injective (congrArg (fun u : Equiv.Perm (I m) => u i) h)

theorem encode_hit (d : I m ≃ Fin (2 * m)) (q : Blocks m) : hit d (encode d q) := by
  intro a
  rw [encode_apply, encode_apply]
  exact mirror_sum _ _ _ ((q.2 a).injective.ne (by decide))

theorem encode_surj (d : I m ≃ Fin (2 * m)) {σ : Equiv.Perm (I m)} (h : hit d σ) :
    ∃ q, encode d q = σ := by
  let u := σ.trans (anchor d).symm
  have he (x : I m) : mirror m (u x) = d (σ x) := by
    rw [← anchor_place d (u x)]
    exact congrArg d ((anchor d).apply_symm_apply (σ x))
  have hu (a : Fin m) : (u (a, false)).1 = (u (a, true)).1 := by
    apply mirror_pair
    rw [he, he]
    exact h a
  obtain ⟨q, hq⟩ := permute_range u hu
  refine ⟨q, ?_⟩
  rw [encode, hq]
  exact Equiv.ext (fun x => (anchor d).apply_symm_apply (σ x))

theorem card_blocks (m : ℕ) : Fintype.card (Blocks m) = m.factorial * 2 ^ m := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_bool]
  rfl

end Lec.Anti
