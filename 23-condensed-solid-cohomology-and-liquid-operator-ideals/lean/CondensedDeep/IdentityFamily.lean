import CondensedDeep.IdentityOrbit

/-! A single linear family with simultaneous tails for every column. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section

namespace CondensedDeep.Grass
open Module Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime]
  {G V : Type} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
  [AddCommGroup V] [Module (ZMod q) V] [Fintype V]

lemma evaluation_average [Fintype (G →ₗ[ZMod q] V)] (g : G) (hg : g ≠ 0)
    (f : V → ℕ) :
    Fintype.card V * (∑ A : G →ₗ[ZMod q] V, f (A g)) =
      Fintype.card (G →ₗ[ZMod q] V) * ∑ x, f x := by
  let e := (Module.finBasis (ZMod q) G).equivFun
  have hh : e g ≠ 0 := (map_ne_zero_iff e e.injective).mpr hg
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
  change e g i ≠ 0 at hi
  let l : G →ₗ[ZMod q] ZMod q := (LinearMap.proj i).comp e.toLinearMap
  let d (x : V) := l.smulRight ((e g i)⁻¹ • x)
  have hd (x : V) : d x g = x := smul_inv_smul₀ hi _
  have h₁ (x : V) : ∑ A : G →ₗ[ZMod q] V, f (A g + x) =
      ∑ A : G →ₗ[ZMod q] V, f (A g) := by
    calc
      _ = ∑ A : G →ₗ[ZMod q] V, f ((A + d x) g) := by simp only [LinearMap.add_apply,hd]
      _ = _ := Equiv.sum_comp (Equiv.addRight (d x)) (fun A : G →ₗ[ZMod q] V => f (A g))
  have h₂ (A : G →ₗ[ZMod q] V) : ∑ x, f (A g + x) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addLeft (A g)) f
  calc
    _ = ∑ x : V, ∑ A : G →ₗ[ZMod q] V, f (A g + x) := by
      simp only [h₁,sum_const,card_univ,smul_eq_mul]
    _ = _ := by rw [sum_comm]; simp only [h₂,sum_const,card_univ,smul_eq_mul]

lemma linear_draw (G : Type) [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    (f : V → ℕ) {b : ℕ} (hb : ∑ x, f x ≤ b * Fintype.card V) :
    ∃ A : G →ₗ[ZMod q] V, ∑ g ∈ univ.erase (0 : G), f (A g) ≤ b * Fintype.card G := by
  let H := G →ₗ[ZMod q] V
  let _ : Finite H := hom_finite (q := q) G V
  let _ : Fintype H := Fintype.ofFinite H
  let T := univ.erase (0 : G)
  let Z (A : H) := ∑ g ∈ T, f (A g)
  obtain ⟨A,_,ha⟩ := exists_min_image (univ : Finset H) Z univ_nonempty
  have hw (g) (hg : g ∈ T) : ∑ M : H, f (M g) ≤ Fintype.card H * b := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
    rw [evaluation_average g (mem_erase.mp hg).1,mul_left_comm (Fintype.card V),mul_comm _ b]
    exact Nat.mul_le_mul_left _ hb
  refine ⟨A,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := H))
  calc
    _ = ∑ _M : H, Z A := by simp [Z,T]
    _ ≤ ∑ M : H, Z M := sum_le_sum ha
    _ = ∑ g ∈ T, ∑ M : H, f (M g) := sum_comm
    _ ≤ ∑ _g ∈ T, Fintype.card H * b := sum_le_sum hw
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm T.card,← mul_assoc]; gcongr; exact card_le_univ T

theorem family (q : ℕ) [Fact q.Prime] (G V : Type)
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    [AddCommGroup V] [Module (ZMod q) V] [Fintype V]
    (hq : 2*finrank (ZMod q) V ≤ q) (r : ℕ) :
    ∃ A : G →ₗ[ZMod q] Module.End (ZMod q) V,
      (∑ g ∈ univ.erase (0 : G), (invariantSpaces r (A g)).card^3 ≤
        2 * (finrank (ZMod q) V + 1)^8 * Fintype.card G) ∧
      ∀ h : G, ∀ b : ℕ, ((univ.erase h).filter
        (fun g => b ≤ (invariantSpaces r (A g - A h)).card)).card * b^3 ≤
          2 * (finrank (ZMod q) V + 1)^8 * Fintype.card G := by
  let E := Module.End (ZMod q) V
  let _ : Finite E := hom_finite (q := q) V V
  let _ : Fintype E := Fintype.ofFinite E
  let f (x : E) := (invariantSpaces r x).card^3
  have hc : Fintype.card E = q^(finrank (ZMod q) V * finrank (ZMod q) V) := by
    unfold E Module.End
    rw [Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,Module.finrank_linearMap]
  obtain ⟨A,ha⟩ := linear_draw (q := q) G f ((third_moment hq r).trans_eq
    (congrArg (fun n => 2 * (finrank (ZMod q) V + 1)^8 * n) hc.symm))
  refine ⟨A,ha,fun h b => ?_⟩
  let S := (univ.erase h).filter (fun g => b ≤ (invariantSpaces r (A g - A h)).card)
  have hs (g) (hg : g ∈ S) : b^3 ≤ f (A (g-h)) := by
    rw [map_sub]
    exact Nat.pow_le_pow_left (mem_filter.mp hg).2 _
  have ht : S.image (fun g => g-h) ⊆ univ.erase (0 : G) := by
    intro j hj
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_erase.mp (mem_filter.mp hg).1).1,mem_univ _⟩
  refine le_trans ?_ ha
  calc
    _ = ∑ _g ∈ S, b^3 := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ g ∈ S, f (A (g-h)) := sum_le_sum hs
    _ = ∑ j ∈ S.image (fun g => g-h), f (A j) :=
      by rw [sum_image (fun _ _ _ _ he => sub_left_inj.mp he)]
    _ ≤ _ := sum_le_sum_of_subset ht

end CondensedDeep.Grass
