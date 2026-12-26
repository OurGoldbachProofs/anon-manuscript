import TwistCompatibility.Genus2.Family.ParityCoordinates

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open Module Submodule LinearMap
local notation "𝔹" => ZMod 2

def scalarForm (w : Place) : LinearMap.BilinForm 𝔹 Scalar :=
  LinearMap.mk₂ 𝔹 (hilb w)
    (by intros; cases w <;> simp only [hilb,Pi.add_apply] <;> ring)
    (by intros; cases w <;> simp only [hilb,Pi.smul_apply,smul_eq_mul] <;> ring)
    (by intros; cases w <;> simp only [hilb,Pi.add_apply] <;> ring)
    (by intros; cases w <;> simp only [hilb,Pi.smul_apply,smul_eq_mul] <;> ring)

section Products
variable {ι : Type} [Fintype ι] (w : ι → Place)

def sumForm (B : ∀ i, LinearMap.BilinForm 𝔹 (Local (w i))) : LinearMap.BilinForm 𝔹 (Ambient w) :=
  LinearMap.mk₂ 𝔹 (fun x y => ∑ i, B i (x i) (y i))
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])

theorem sum_nondegenerate (B : ∀ i, LinearMap.BilinForm 𝔹 (Local (w i)))
    (nd : ∀ i, (B i).Nondegenerate) : (sumForm w B).Nondegenerate := by
  classical
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  funext i
  apply (nd i).1
  intro y
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx)
    (Pi.single (M := fun j => Local (w j)) i y)
  change ∑ j, B j (x j) (Pi.single (M := fun k => Local (w k)) i y j) = 0 at h
  rw [Finset.sum_eq_single i] at h
  · rwa [Pi.single_eq_same] at h
  · intro j _ hn
    rw [Pi.single_eq_of_ne hn,map_zero]
  · simp

def totalForm (x : Ambient w) : 𝔹 := ∑ i, quad (w i) (x i)

theorem sum_polar (B : ∀ i, LinearMap.BilinForm 𝔹 (Local (w i)))
    (polar : ∀ i x y, quad (w i) (x+y) = quad (w i) x + quad (w i) y + B i x y)
    (x y : Ambient w) :
    totalForm w (x+y) = totalForm w x + totalForm w y + sumForm w B x y := by
  simp only [totalForm,Pi.add_apply,polar,Finset.sum_add_distrib]
  rfl

theorem plane_rank : finrank 𝔹 (productSpace w Place.B) = ∑ i, (w i).h := by
  change finrank 𝔹 (Submodule.pi Set.univ fun i => fixed (w i)) = _
  rw [product_rank w]
  simp only [(surplus_exact _).1]

theorem plane_intersection :
    finrank 𝔹 (productSpace w Place.B ⊓ productSpace w Place.L : Submodule 𝔹 (Ambient w)) =
      ∑ i, ((w i).h / 2 + (w i).e) := by
  have he : productSpace w Place.B ⊓ productSpace w Place.L =
      Submodule.pi Set.univ (fun i => fixed (w i) ⊓ allowed (w i)) := by
    ext x
    simp only [productSpace,mem_inf,mem_pi,Set.mem_univ,forall_const,fixed,allowed]
    exact forall_and.symm
  rw [he,product_rank w]
  simp only [(surplus_exact _).2.2]

/-- Replace the untwisted charts by the fixed plane on both sides of the comparison. -/
theorem plane_comparison (G : Submodule 𝔹 (Ambient w))
    (dim : finrank 𝔹 G = ∑ i, (w i).h)
    (hg : ∀ x ∈ G, totalForm w x = 0)
    (h : ∀ i, (∃ B : LinearMap.BilinForm 𝔹 (Local (w i)), B.Nondegenerate ∧
      ∀ x y, quad (w i) (x+y) = quad (w i) x + quad (w i) y + B x y) ∧
      (∀ x ∈ fixed (w i), quad (w i) x = 0) ∧ (∀ x ∈ allowed (w i), quad (w i) x = 0)) :
    finrank 𝔹 (G ⊓ productSpace w Place.L : Submodule 𝔹 (Ambient w)) ≡
      finrank 𝔹 (G ⊓ productSpace w Place.B : Submodule 𝔹 (Ambient w)) +
        ((∑ i, (w i).h) - ∑ i, ((w i).h / 2 + (w i).e)) [MOD 2] := by
  choose B hnd hp using fun i => (h i).1
  have nd := sum_nondegenerate w B hnd
  have pol := sum_polar w B hp
  have sym : (sumForm w B).IsSymm := by
    constructor
    intro x y
    have e := pol y x
    rw [add_comm y x,pol,add_comm (totalForm w y) (totalForm w x)] at e
    exact add_left_cancel e
  have ha : ∀ x ∈ productSpace w Place.B, totalForm w x = 0 := fun _ hx =>
    Finset.sum_eq_zero fun i _ => (h i).2.1 _ (mem_pi.mp hx i (Set.mem_univ _))
  have hb : ∀ x ∈ productSpace w Place.L, totalForm w x = 0 := fun _ hx =>
    Finset.sum_eq_zero fun i _ => (h i).2.2 _ (mem_pi.mp hx i (Set.mem_univ _))
  have hc := TripleParity.comparison nd sym
    (maximal nd _ pol (by rw [dim,ambient_rank]) hg)
    (maximal nd _ pol (by rw [plane_rank,ambient_rank]) ha)
    (maximal nd _ pol (by rw [new_rank,ambient_rank]) hb) _ pol hg ha hb
  rwa [plane_rank,plane_intersection] at hc

end Products
end TwistCompatibility.Genus2.Curves.CurveH.Comparison
