import EquivariantIwasawaTwists.Blocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Blocks
open Representation LinearMap Module Matrix
noncomputable section

variable {k G V W : Type} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

theorem even_of_skew [FiniteDimensional k V] (odd : (2 : k) ≠ 0)
    (B : LinearMap.BilinForm k V) (nd : B.Nondegenerate)
    (sk : ∀ x y, B y x = -B x y) : Even (finrank k V) := by
  let b := Module.finBasis k V
  let M := LinearMap.BilinForm.toMatrix b B
  have inv : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp nd
  have s : Mᵀ = -M := by
    ext i j
    simp only [M,transpose_apply,Matrix.neg_apply,LinearMap.BilinForm.toMatrix_apply]; exact sk (b i) (b j)
  by_contra he
  have h := Nat.not_even_iff_odd.mp he
  have z := det_transpose M
  rw [s,det_neg,Fintype.card_fin,h.neg_one_pow,neg_one_mul] at z
  exact (mul_ne_zero odd inv) (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact z)

theorem factor (B : LinearMap.BilinForm k W) (h : Stable σ B)
    (L : ρ.IntertwiningMap ρ.dual) (one : finrank k (ρ.IntertwiningMap ρ.dual) = 1)
    {x y : V} (norm : L x y = 1) (f t : ρ.IntertwiningMap σ) (v w : V) :
    B (f v) (t w) = pairing ρ ρ B σ x y f t * L v w := by
  have nz : L ≠ 0 := fun e => zero_ne_one ((congrArg (fun l : ρ.IntertwiningMap ρ.dual =>
    l x y) e.symm).trans norm)
  have span := (finrank_eq_one_iff_of_ne_zero L nz).mp one
  have mem : cross B h f t ∈ Submodule.span k {L} := by rw [span]; trivial
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  have value (i j : V) : B (f i) (t j) = a * L i j :=
    congrArg (fun l : ρ.IntertwiningMap ρ.dual => l i j) ha.symm
  change B (f v) (t w) = B (f x) (t y) * L v w
  rw [value,value,norm,mul_one]

/-- One-dimensional invariant form space over a splitting field.
The ambient transposition sign is multiplied by the simple factor's sign. -/
theorem sign (B : LinearMap.BilinForm k W) (h : Stable σ B)
    (L : ρ.IntertwiningMap ρ.dual) (one : finrank k (ρ.IntertwiningMap ρ.dual) = 1)
    {x y : V} (norm : L x y = 1) {a b : k}
    (sa : ∀ v w, B w v = a * B v w) (sb : ∀ v w, L w v = b * L v w)
    (f t : ρ.IntertwiningMap σ) :
    pairing ρ ρ B σ x y t f = (a*b) * pairing ρ ρ B σ x y f t := by
  change B (t x) (f y) = _
  rw [sa,factor B h L one norm f t y x,sb x y,norm]
  ring

theorem perfect [Finite G] [FiniteDimensional k W] [ρ.IsIrreducible]
    (card : IsUnit (Nat.card G : k)) (B : LinearMap.BilinForm k W)
    (h : Stable σ B) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (L : ρ.IntertwiningMap ρ.dual) {x y : V} (norm : L x y = 1) (rev : L y x ≠ 0) :
    (pairing ρ ρ B σ x y).Nondegenerate := by
  constructor
  · intro f hf
    by_contra ne
    obtain ⟨t,ht⟩ := separates card B h nd L rev f ne
    exact ht ((alt.neg_eq _ _).symm.trans (neg_eq_zero.mpr (hf t)))
  · intro f hf
    by_contra ne
    obtain ⟨g,hg⟩ := separates card B h nd L (show L x y ≠ 0 by rw [norm]; exact one_ne_zero) f ne
    exact hg (hf g)

theorem dichotomy [Finite G] [FiniteDimensional k W] [ρ.IsIrreducible]
    [FiniteDimensional k (ρ.IntertwiningMap σ)]
    (card : IsUnit (Nat.card G : k)) (odd : (2:k) ≠ 0)
    (B : LinearMap.BilinForm k W) (h : Stable σ B) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (L : ρ.IntertwiningMap ρ.dual) (one : finrank k (ρ.IntertwiningMap ρ.dual) = 1)
    {x y : V} (norm : L x y = 1) :
    ((∀ v w, L w v = L v w) →
      (pairing ρ ρ B σ x y).IsAlt ∧ Even (finrank k (ρ.IntertwiningMap σ))) ∧
    ((∀ v w, L w v = -L v w) →
      ∀ f t, pairing ρ ρ B σ x y t f = pairing ρ ρ B σ x y f t) := by
  have a (v w : W) : B w v = (-1:k) * B v w := by rw [neg_one_mul,alt.neg_eq]
  constructor
  · intro sym
    have sk (f t : ρ.IntertwiningMap σ) :
        pairing ρ ρ B σ x y t f = -pairing ρ ρ B σ x y f t := by
      simpa using sign B h L one norm a (b := 1) (fun i j => by rw [one_mul,sym i j]) f t
    refine ⟨fun f => ?_,even_of_skew odd _ (perfect card B h alt nd L norm (by rw [sym x y,norm]; exact one_ne_zero)) sk⟩
    apply (mul_eq_zero.mp _).resolve_left odd
    rw [two_mul,← neg_eq_iff_add_eq_zero]
    exact (sk f f).symm
  · intro sym f t
    simpa using sign B h L one norm a (b := -1) (fun i j => by rw [neg_one_mul,sym i j]) f t

end
end Blocks
end EquivariantIwasawaTwists
