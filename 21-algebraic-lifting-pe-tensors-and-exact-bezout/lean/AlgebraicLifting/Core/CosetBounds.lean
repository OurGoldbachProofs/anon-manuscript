import AlgebraicLifting.Core.CosetSpectrum

noncomputable section
namespace AlgebraicLifting.Core.Spectrum
open Finset
open scoped Classical
variable {G S : Type} [CommGroup G] [Fintype G] [Fintype S]

abbrev Labels (T : G →* G) := Additive (G ⧸ T.range)
def label (T : G →* G) (z : G) : Labels T := Additive.ofMul (QuotientGroup.mk' T.range z)

variable [DecidableEq G]

theorem label_card (T : G →* G) : Fintype.card (Labels T) = Nat.card T.ker := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := T.range))
  rw [Fintype.card_additive,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card,
    Subgroup.index_mul_card,← Subgroup.index_ker T,Subgroup.card_mul_index]

omit [Fintype G] [DecidableEq G] in
theorem label_eq (T : G →* G) (x z : G) :
    label T x = label T z ↔ ∃ y, x = z * T y := by
  rw [eq_comm]
  change (z : G ⧸ T.range) = (x : G ⧸ T.range) ↔ _
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  exact exists_congr fun y => by rw [eq_inv_mul_iff_mul_eq,eq_comm]

theorem hits_load (T : G →* G) (x : S → G) (z : G) :
    hits x T z = load (label T ∘ x) (label T z) * Nat.card T.ker := by
  let B := {s // (label T ∘ x) s = label T z}
  let R := {p : G × S // x p.2 = z * T p.1}
  choose y hy using fun s : B => (label_eq T (x s.val) z).mp s.property
  let f : B × T.ker → R := fun a => ⟨(y a.1 * a.2.val, a.1.val), by
    rw [hy, map_mul, show T a.2.val = 1 from a.2.property,mul_one]⟩
  have inj : Function.Injective f := by
    rintro ⟨s,g⟩ ⟨t,h⟩ e
    have es : s = t := Subtype.ext (congrArg (fun a : R => a.val.2) e)
    subst t
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (congrArg (fun a : R => a.val.1) e :
      y s * g.val = y s * h.val)))
  have surj : Function.Surjective f := by
    rintro ⟨⟨g,s⟩,hs⟩
    let a : B := ⟨s,(label_eq T (x s) z).mpr ⟨g,hs⟩⟩
    have he : T (y a) = T g := mul_left_cancel ((hy a).symm.trans hs)
    refine ⟨(a,⟨(y a)⁻¹ * g, ?_⟩),Subtype.ext (Prod.ext (mul_inv_cancel_left _ _) rfl)⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  rw [hits,← Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),
    Fintype.card_prod,Nat.card_eq_fintype_card]
  simp only [load,B,← Nat.card_eq_fintype_card]

theorem cosetCap (T : G →* G) (x : S → G) {D : ℕ} (h : ∀ z, hits x T z ≤ D)
    (a : Labels T) : load (label T ∘ x) a ≤ D / Nat.card T.ker := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective T.range a.toMul
  have he : label T z = a := congrArg Additive.ofMul hz
  rw [← he,Nat.le_div_iff_mul_le Nat.card_pos,← hits_load]
  exact h z

def loss (T : G →* G) (D N : ℕ) := Nat.card T.ker * (D / Nat.card T.ker) - N

theorem spectralBounds (T : G →* G) (x : S → G) {D : ℕ} (h : ∀ z, hits x T z ≤ D) :
    let δ := loss T D (Fintype.card S)
    let n := load (label T ∘ x)
    (∀ χ : AddChar (Labels T) ℂ, χ ≠ 0 → ‖∑ s, χ (label T (x s))‖ ≤ (δ : ℝ)) ∧
    (∑ χ ∈ univ.erase (0 : AddChar (Labels T) ℂ), ‖∑ s, χ (label T (x s))‖ ^ 2) =
      (Nat.card T.ker : ℝ) * (∑ a, (n a : ℝ) ^ 2) - (Fintype.card S : ℝ) ^ 2 ∧
    energy n ≤ (Fintype.card S : ℝ) * δ := by
  intro δ n
  have hd : deficit n (D / Nat.card T.ker) = δ := by
    rw [deficit,label_card,load_sum]; rfl
  refine ⟨fun χ hχ => ?_, ?_, ?_⟩
  · simpa only [← hd,n,load_coeff,Function.comp_apply] using
      characterBound _ (cosetCap T x h) χ hχ
  · simpa only [n,energy,load_coeff,Function.comp_apply,load_sum,label_card] using
      energyFormula n
  · simpa only [← hd,n,load_sum] using energyBound _ (cosetCap T x h)

end AlgebraicLifting.Core.Spectrum
