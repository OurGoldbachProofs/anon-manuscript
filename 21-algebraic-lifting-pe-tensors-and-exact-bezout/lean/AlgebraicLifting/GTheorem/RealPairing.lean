import AlgebraicLifting.GTheorem.RealLefschetz

/-! The central pairing descends to the first row space; its primitive subspace has strictly negative square. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.RealStar
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {n : ℕ} {s : Finset (Fin (n+2) → ℝ)} {o : Fin (n+2) → ℝ} {B : TopFan s o}
  {q : U (n+2)} {I J : Finset (Idx (n+2))} {j k : Idx (n+2)}
  {w z : Row s → ℝ} (p : ChamberPolar B.D)

abbrev OneRow (p : ChamberPolar B.D) (j : Idx (n+2)) (q : U (n+2)) :=
  ↥(rowSpace p {j} q)

def support (x : OneRow p j q) : Row s → ℝ :=
  Classical.choose (image_singleton p j q x.property)

theorem represents (x : OneRow p j q) :
    testMap p {j} j (support p x) = x.val :=
  Classical.choose_spec (image_singleton p j q x.property)

def pairing (x y : OneRow p j q) := H p (support p x) (support p y)

theorem H_symm (w z : Row s → ℝ) : H p w z = H p z w :=
  p.facetPair_symm _ _ _ _

theorem H_sub (x y z : Row s → ℝ) (t : ℝ) :
    H p (x - t • y) z = H p x z - t * H p y z :=
  p.facetPair_sub _ _ _ _ _ _

theorem H_well_defined (hj : ({j} : Finset _) ⊆ Star.slots (n+2)) {w' : Row s → ℝ}
    (he : testMap p {j} j w = testMap p {j} j w') (z : Row s → ℝ) : H p w z = H p w' z := by
  obtain ⟨k,hk,hk'⟩ := free_slot (show ({j} : Finset _).card < n+2 by simp)
  have h := detect p hj (mem_singleton_self _) hk hk' (w := w - (1:ℝ) • w')
    (by rw [one_smul,map_sub,he,sub_self]) z
  rw [H_sub,one_mul,sub_eq_zero] at h
  exact h

theorem pairing_eq (hj : ({j} : Finset _) ⊆ Star.slots (n+2)) {x y : OneRow p j q}
    (hx : testMap p {j} j w = x.val) (hy : testMap p {j} j z = y.val) :
    pairing p x y = H p w z := by
  rw [pairing,H_well_defined p hj ((represents p x).trans hx.symm),H_symm,
    H_well_defined p hj ((represents p y).trans hy.symm),H_symm]

theorem pairing_symm (x y : OneRow p j q) : pairing p x y = pairing p y x :=
  H_symm p _ _

theorem pairing_sub (hj : ({j} : Finset _) ⊆ Star.slots (n+2)) (x y z : OneRow p j q) (t : ℝ) :
    pairing p (x - t • y) z = pairing p x z - t * pairing p y z := by
  have e : testMap p {j} j (support p x - t • support p y) = (x - t • y).val := by
    rw [map_sub,map_smul,represents,represents]
    rfl
  rw [pairing_eq p hj e (represents p z),H_sub]
  rfl

theorem pairing_linear (hj : ({j} : Finset _) ⊆ Star.slots (n+2))
    (x y z : OneRow p j q) (t : ℝ) :
    pairing p (x + t • y) z = pairing p x z + t * pairing p y z := by
  have h := pairing_sub p hj x y z (-t)
  have e : (-t) • y = -(t • y) := by
    apply Subtype.ext
    funext W
    exact neg_mul t (y.val W)
  rw [e,sub_neg_eq_add,neg_mul,sub_neg_eq_add] at h
  exact h

theorem pairing_nondegenerate (c : Context s o) (g : Direction B q)
    (hj : ({j} : Finset _) ⊆ Star.slots (n+2))
    (x : OneRow p j q) (hx : ∀ y, pairing p x y = 0) : x = 0 := by
  have h (z) : testMap p {j} j z ∈ rowSpace p {j} q := by
    rw [testMap_eq p (mem_singleton_self _)]
    exact entry_mem p g.down g.trans (slot_zero hj) _
  apply Subtype.ext
  rw [← represents]
  apply kernel_row p c ((slots_mem _).mp (hj (mem_singleton_self _)))
  intro z
  exact (pairing_eq p hj (represents p x) (y := ⟨_,h z⟩) rfl).symm.trans (hx _)

/-- The primitive condition is the vanishing of the actual map to the top row space. -/
theorem hodge_riemann_one (c : Context s o) (g : Direction B q)
    (hj : ({j} : Finset _) ⊆ Star.slots (n+2))
    (x : OneRow p j q) (hx : x ≠ 0)
    (hp : multiply p g hj (Subset.refl _) x = 0) :
    0 < (-1 : ℝ) ^ 1 * pairing p x x := by
  have he : evaluate B (Subset.refl (Star.slots (n+2))) x.val = 0 :=
    congrArg Subtype.val hp
  rw [← represents,image_eval p hj] at he
  have h := congrFun he (Star.central B)
  rw [test_central p (Subset.refl _) (hj (mem_singleton_self _))] at h
  have hm := p.facetPair_nonpos (some none) (F := fun _ => B.h) (fun _ => B.mem) B.mem h
  rw [pow_one,neg_one_mul,neg_pos]
  apply lt_of_le_of_ne hm
  intro hz
  apply hx
  apply Subtype.ext
  rw [← represents]
  exact kernel_row p c ((slots_mem _).mp (hj (mem_singleton_self _)))
    (p.facetPair_radical (some none) (F := fun _ => B.h) (fun _ => B.mem) B.mem h hz)

end AlgebraicLifting.GTheorem.RealStar
