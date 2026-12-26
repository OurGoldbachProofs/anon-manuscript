import TwistCompatibility.Genus2.Family.ParityComparison
import TwistCompatibility.Genus2.Minors.TripleParity

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open Module Submodule
local notation "𝔹" => ZMod 2

def untwisted (w : Place) : Submodule 𝔹 (Local w) := rowSpace (2*w.h) (reference w)

theorem dim_untwisted (w : Place) : finrank 𝔹 (untwisted w) = w.h :=
  (rank_span _ _ (bounded_spec.mp (reference_check w).2)).symm.trans (reference_check w).1

section Product
variable {ι : Type} [Fintype ι] (w : ι → Place)

abbrev Ambient := ∀ i, Local (w i)

def productSpace (L : Place → List ℕ) : Submodule 𝔹 (Ambient w) :=
  Submodule.pi Set.univ (fun i => rowSpace (2*(w i).h) (L (w i)))

def coordinates (S : ∀ i, Submodule 𝔹 (Local (w i))) :
    (Submodule.pi Set.univ S) ≃ₗ[𝔹] (∀ i, S i) where
  toFun x := fun i => ⟨x.val i, mem_pi.mp x.property i (Set.mem_univ _)⟩
  invFun x := ⟨fun i => (x i).val,mem_pi.mpr fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem product_rank (S : ∀ i, Submodule 𝔹 (Local (w i))) :
    finrank 𝔹 (Submodule.pi Set.univ S) = ∑ i, finrank 𝔹 (S i) := by
  rw [(coordinates w S).finrank_eq,finrank_pi_fintype]

theorem old_rank : finrank 𝔹 (productSpace w reference) = ∑ i, (w i).h := by
  change finrank 𝔹 (Submodule.pi Set.univ fun i => untwisted (w i)) = _
  rw [product_rank w]
  simp only [dim_untwisted]

theorem new_rank : finrank 𝔹 (productSpace w Place.L) = ∑ i, (w i).h := by
  change finrank 𝔹 (Submodule.pi Set.univ fun i => allowed (w i)) = _
  rw [product_rank w]
  simp only [(surplus_exact _).2.1]

theorem ambient_rank : finrank 𝔹 (Ambient w) = 2 * ∑ i, (w i).h := by
  unfold Ambient
  rw [finrank_pi_fintype,Finset.mul_sum]
  simp only [Local,finrank_pi,Fintype.card_fin]

omit [Fintype ι] in
theorem intersection :
    productSpace w reference ⊓ productSpace w Place.L =
      Submodule.pi Set.univ (fun i => untwisted (w i) ⊓ allowed (w i)) := by
  ext x
  simp only [productSpace,mem_inf,mem_pi,Set.mem_univ,forall_const,untwisted,allowed]
  exact forall_and.symm

theorem codimension :
    finrank 𝔹 (productSpace w reference) -
      finrank 𝔹 (productSpace w reference ⊓ productSpace w Place.L : Submodule 𝔹 (Ambient w)) =
      ∑ i, codim (w i) := by
  rw [old_rank,intersection,product_rank w,← Finset.sum_tsub_distrib]
  · rfl
  · intro i _
    exact (Submodule.finrank_mono inf_le_left).trans (dim_untwisted _).le

variable {V : Type} [AddCommGroup V] [Module 𝔹 V] [FiniteDimensional 𝔹 V]
    {H : LinearMap.BilinForm 𝔹 V}

theorem maximal (nd : H.Nondegenerate) (Q : V → 𝔹)
    (polar : ∀ x y, Q (x+y) = Q x + Q y + H x y)
    {S : Submodule 𝔹 V} (dim : finrank 𝔹 V = 2 * finrank 𝔹 S)
    (h : ∀ x ∈ S, Q x = 0) : H.orthogonal S = S := by
  have he := dimensionPerp nd S
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (by omega)).symm
  intro x hx
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  have eq := polar y x
  rw [h _ (S.add_mem hy hx),h y hy,h x hx,zero_add,zero_add] at eq
  exact eq.symm

theorem product_comparison (G : Submodule 𝔹 (Ambient w))
    {B : LinearMap.BilinForm 𝔹 (Ambient w)} (nd : B.Nondegenerate)
    (Q : Ambient w → 𝔹) (polar : ∀ x y, Q (x+y) = Q x + Q y + B x y)
    (dim : finrank 𝔹 G = ∑ i, (w i).h)
    (hg : ∀ x ∈ G, Q x = 0) (ha : ∀ x ∈ productSpace w reference, Q x = 0)
    (hb : ∀ x ∈ productSpace w Place.L, Q x = 0) :
    finrank 𝔹 (G ⊓ productSpace w Place.L : Submodule 𝔹 (Ambient w)) ≡
      finrank 𝔹 (G ⊓ productSpace w reference : Submodule 𝔹 (Ambient w)) +
        ∑ i, codim (w i) [MOD 2] := by
  have sym : B.IsSymm := by
    constructor
    intro x y
    have e := polar y x
    rw [add_comm y x,polar,add_comm (Q y) (Q x)] at e
    exact add_left_cancel e
  rw [← codimension]
  exact TripleParity.comparison nd sym (maximal nd Q polar (by rw [dim,ambient_rank]) hg)
    (maximal nd Q polar (by rw [old_rank,ambient_rank]) ha)
    (maximal nd Q polar (by rw [new_rank,ambient_rank]) hb) Q polar hg ha hb

end Product

abbrev Index (d : ℤ) := Fin 6 ⊕ ↥d.natAbs.primeFactors

def sites (d : ℤ) : Index d → Place
  | .inl i => ![.real (realIndex d), .dyadic (twoIndex d), .three (symbol 3 d),
      .five (oddIndex 5 d), .eleven (oddIndex 11 d), .sixtyOne (oddIndex 61 d)] i
  | .inr p => .fresh (freshIndex p.val d)

theorem all_sites (d : ℤ) : (∑ i, codim (sites d i)) = total d := by
  have he : ∑ p ∈ d.natAbs.primeFactors, codim (.fresh (freshIndex p d)) =
      ∑ p : ↥d.natAbs.primeFactors, codim (.fresh (freshIndex p.val d)) :=
    Finset.sum_subtype _ (fun _ => Iff.rfl) _
  rw [Fintype.sum_sum_type,total,he]
  congr 1
  simp [sites, Fin.sum_univ_succ,add_assoc]

theorem squarefree_even {d : ℤ} (hd : FreshTwist d)
    (G : Submodule 𝔹 (Ambient (sites d)))
    {B : LinearMap.BilinForm 𝔹 (Ambient (sites d))} (nd : B.Nondegenerate)
    (Q : Ambient (sites d) → 𝔹) (polar : ∀ x y, Q (x+y) = Q x + Q y + B x y)
    (dim : finrank 𝔹 G = ∑ i, (sites d i).h)
    (hg : ∀ x ∈ G, Q x = 0) (ha : ∀ x ∈ productSpace (sites d) reference, Q x = 0)
    (hb : ∀ x ∈ productSpace (sites d) Place.L, Q x = 0)
    (hbase : finrank 𝔹 (G ⊓ productSpace (sites d) reference :
      Submodule 𝔹 (Ambient (sites d))) = unreduced model charts 1) :
    Even (finrank 𝔹 (G ⊓ productSpace (sites d) Place.L :
      Submodule 𝔹 (Ambient (sites d))) - 4) := by
  have h := product_comparison (sites d) G nd Q polar dim hg ha hb
  rw [all_sites,hbase,signed_units.1,Nat.ModEq] at h
  have he := Nat.even_iff.mp (sum_even hd)
  rw [Nat.even_iff]
  omega

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
