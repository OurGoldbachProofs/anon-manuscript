import AllGenusCasselsTate.Blocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

open Module LinearMap

abbrev Vec (n : ℕ) := Fin n → F
abbrev Pairing (n : ℕ) := LinearMap.BilinForm F (Vec n)

/-- Arithmetic inputs in coordinates. The torsion slot refers to an injective
Kummer image, and higher is the dimension of twice the four-torsion of Sha. -/
structure Descent (m : ℕ) where
  dim : ℕ
  ct : Pairing dim
  alt : Alt ct
  torsion : Submodule F (Vec dim)
  mw : Submodule F (Vec dim)
  image : Submodule F (Vec dim)
  rank : ℕ
  sha : ℕ
  higher : ℕ
  counted : finrank F torsion = m
  points : torsion ≤ mw
  pointsLift : mw ≤ image
  radical : ker ct = image
  free : finrank F mw = m + rank
  kummer : dim = finrank F mw + sha
  snake : finrank F image = finrank F mw + higher

variable {m t : ℕ}

def Exact (A : Descent m) (t : ℕ) : Prop :=
  A.dim = m + 2*t ∧ rk A.ct = 2*t ∧ A.rank = 0 ∧ A.image = A.torsion ∧
    A.sha = 2*t ∧ A.higher = 0

theorem rank_sum (A : Descent m) : rk A.ct + finrank F A.image = A.dim := by
  have e := A.ct.finrank_range_add_finrank_ker
  rw [A.radical,finrank_pi,Fintype.card_fin] at e
  exact e

theorem exact_of_full (A : Descent m) (size : A.dim = m + 2*t) (full : rk A.ct = 2*t) :
    Exact A t := by
  have s := rank_sum A
  have k := A.kummer
  have f := A.free
  have a := A.snake
  have e : finrank F A.image = m := by omega
  have sub := A.points.trans A.pointsLift
  exact ⟨size,full,by omega,(Submodule.eq_of_le_of_finrank_le sub
    (e.trans A.counted.symm).le).symm,by omega,by omega⟩

theorem exact_of_image (A : Descent m) (size : A.dim = m + 2*t)
    (h : ker A.ct = A.torsion) : Exact A t := by
  have e := rank_sum A
  rw [← A.radical,h,A.counted] at e
  exact exact_of_full A size (by omega)

/-- It suffices to exclude order four. No finiteness assumption on the ambient group. -/
theorem no_longer_chain {G : Type} [AddCommGroup G]
    (short : ∀ x : G, (4:ℕ) • x = 0 → (2:ℕ) • x = 0)
    (x : G) (n : ℕ) (h : (2^n : ℕ) • x = 0) : (2:ℕ) • x = 0 := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_smul] at h
    rw [h,smul_zero]
  | succ n ih =>
    apply short
    rw [show 4 = (2:ℕ)*2 from rfl,mul_smul]
    apply ih
    rwa [← mul_smul,← pow_succ]

/-- Arithmetic data for one new split block. The old evaluation on the
radical is an isomorphism; the evaluation on the other classes is unrestricted. -/
structure Step (A B : Descent m) where
  project : Vec B.dim →ₗ[F] Vec A.dim
  eval : Vec A.dim →ₗ[F] Vec m
  weil : Pairing m
  nondegenerate : Function.Injective weil
  onto : Function.Surjective project
  newTorsion : ker project = B.torsion
  cover : ∀ v, ∃ x ∈ A.torsion, eval x = v
  embeds : ∀ x ∈ A.torsion, eval x = 0 → x = 0
  comparison : ∀ x y, B.ct x y =
    A.ct (project x) (project y) + weil (eval (project x)) (eval (project y))

theorem advance {A B : Descent m} (step : Step A B) (h : Exact A t)
    (g : ℕ) (gm : m = 2*g) : Exact B (t+g) := by
  have k : ker A.ct = A.torsion := A.radical.trans h.2.2.2.1
  obtain ⟨hr,hs⟩ := Block.block_rank A.ct step.weil step.eval step.project
    A.alt step.nondegenerate step.onto (by rw [k];exact step.cover)
    (by rw [k];exact step.embeds) B.ct step.comparison
  rw [step.newTorsion,B.counted,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,h.1] at hs
  rw [k,A.counted,h.2.1] at hr
  exact exact_of_full B (by omega) (by omega)

end AllGenusCasselsTate
