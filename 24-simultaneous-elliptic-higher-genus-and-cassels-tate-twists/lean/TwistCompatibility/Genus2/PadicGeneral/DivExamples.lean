import TwistCompatibility.Genus2.PadicGeneral.DivClass

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

open Matrix

/-- The omitted sign and coefficient give exactly this error in the norm
equation whenever the support avoids branch points. -/
theorem raw_trace (hr : Function.Injective r) (hd : d ≠ 0) (h : Reduced r d u v)
    (hn : ∀ i, eval (r i) u ≠ 0) :
    ∑ i, cl (eval (r i) u) = cl ((-d)^u.natDegree) := by
  have hz := zero_sum hr hd h.1 h.2.2.2
  simp only [descent,regular,hn,↓reduceIte,cl_mul (pow_ne_zero _ (neg_ne_zero.mpr hd)) (hn _),
    Finset.sum_add_distrib] at hz
  have ht (a : SC) : ∑ _ : Fin 5, a = a := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,twice]
  rw [ht,CharTwo.add_eq_zero] at hz
  exact hz.symm

theorem raw_zero_iff (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : Reduced r d u v) (hn : ∀ i, eval (r i) u ≠ 0) :
    (∑ i, cl (eval (r i) u) = 0) ↔ IsSquare ((-d)^u.natDegree) := by
  rw [raw_trace hr hd h hn,square_iff hp (pow_ne_zero _ (neg_ne_zero.mpr hd))]

theorem threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] threePrime

def sampleRoots : Fin 5 → ℚ_[3] := embedRoots 3 ![-4,-2,-1,1,2]

theorem sample_inj : Function.Injective sampleRoots :=
  (depth_table (p := 3) ![-4,-2,-1,1,2] (by decide +kernel)).1

/-- The point (0,4) on a monic split quintic over the rationals, viewed at three. -/
theorem sign_counterexample :
    Reduced sampleRoots 1 X (C 4) ∧
    (∑ i, cl (eval (sampleRoots i) X)) = (0,1) ∧
    (∑ i, descent sampleRoots 1 X i) = 0 := by
  have hy : (4 : ℚ_[3])^2 = rhs sampleRoots 1 0 := by
    norm_num [sampleRoots,embedRoots,rhs,Fin.prod_univ_succ]
  have h : Reduced sampleRoots 1 X (C 4) := by simpa using reduced_point hy
  have hn (i : Fin 5) : eval (sampleRoots i) X ≠ 0 := by
    fin_cases i <;> norm_num [sampleRoots,embedRoots]
  refine ⟨h,?_,zero_sum sample_inj one_ne_zero h.1 h.2.2.2⟩
  rw [raw_trace sample_inj one_ne_zero h hn,natDegree_X,pow_one,mn,bit_one]
  rw [ZMod.exists_sq_eq_neg_one_iff]
  decide

/-- A branch difference can be nonzero under descent. Its double always vanishes. -/
theorem branch_difference :
    let a := kummer sampleRoots 1 (sampleRoots 0) + kummer sampleRoots 1 (sampleRoots 1)
    represented sampleRoots 1 a ∧ a ≠ 0 ∧ a+a = 0 := by
  intro a
  have he := (depth_table (p := 3) ![-4,-2,-1,1,2] (by decide +kernel)).2
  have ht : (cl (sampleRoots 0 - sampleRoots 2)).1 = 1 ∧
      (cl (sampleRoots 1 - sampleRoots 2)).1 = 0 := by
    change depths sampleRoots 0 2 = 1 ∧ depths sampleRoots 1 2 = 0
    rw [sampleRoots,he]
    decide +kernel
  refine ⟨point_span_represented sample_inj one_ne_zero (Submodule.add_mem _
    (root_mem sample_inj one_ne_zero _) (root_mem sample_inj one_ne_zero _)),
    ?_,CharTwo.add_self_eq_zero _⟩
  intro h
  have hz : (a 2).1 = 0 := congrArg Prod.fst (congrFun h 2)
  unfold a at hz
  rw [Pi.add_apply,kummer,ite_eq_right (sample_inj.ne (by decide : (0:Fin 5) ≠ 2)),kummer,
    ite_eq_right (sample_inj.ne (by decide : (1:Fin 5) ≠ 2)),cl_square one_ne_zero IsSquare.one,
    zero_add,zero_add,Prod.fst_add,ht.1,ht.2,add_zero] at hz
  exact one_ne_zero hz

attribute [local instance] fivePrime

theorem witness_flip_iff (k : Fin 4) {a : ℚ_[5]} (ha : cl a = (0,1)) (hn : a ≠ 0)
    (s : Family.Fiber 2) :
    projects (curve k) (5*a) s ↔ s 1 = (slope (curve k) 5 (change k) + change k) *ᵥ s 0 := by
  obtain ⟨hr,he⟩ := checked_roots k
  have hp : (5:ℕ) ≠ 2 := by decide
  have hd : (5 : ℚ_[5]) ≠ 0 := by norm_num
  have hh : valTransfer (curve k) 5 * change k = 1 := by rw [he,checked_inverse]
  have ht : valTransfer (curve k) (5*a) * change k = 1 := by
    simpa [valTransfer,cl_mul hd hn,ha] using hh
  rw [projects_iff hr (mul_ne_zero hd hn),graph_image hp hr (mul_ne_zero hd hn) ht]
  exact flip_graph hp hr hd ha hn hh s

end TwistCompatibility.Genus2.PadicGeneral.Mumford
