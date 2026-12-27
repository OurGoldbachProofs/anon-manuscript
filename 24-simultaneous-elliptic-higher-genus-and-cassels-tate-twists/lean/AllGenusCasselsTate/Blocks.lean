import AllGenusCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Block
open Module LinearMap
variable {E V Y : Type} [AddCommGroup E] [Module F E]
    [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
local notation "Form" => LinearMap.BilinForm F

theorem test_zero (B : Form E) (x : E) :
    x ∈ ker B ↔ ∀ y, B x y = 0 :=
  ⟨fun h y => DFunLike.congr_fun (mem_ker.mp h) y, fun h => mem_ker.mpr (LinearMap.ext h)⟩

/-- The projection off the hyperbolic plane spanned by x and y. -/
theorem plane_split (B : Form E) (h : Alt B) (x y : E) (e : B x y = 1) (z : E) :
    ∃! p : F × F, B x (z - p.1 • x - p.2 • y) = 0 ∧
      B y (z - p.1 • x - p.2 • y) = 0 := by
  have hy := (symmetry B h y x).trans e
  refine ⟨(B y z,B x z),by simp [h x,h y,e,hy],?_⟩
  rintro ⟨a,b⟩ hab
  simp only [map_sub,map_smul,h x,h y,e,hy,smul_eq_mul,mul_zero,mul_one,sub_zero,
    sub_eq_zero] at hab
  exact Prod.ext hab.2.symm hab.1.symm

/-- No assumption is made about the evaluation of a complement to the radical. -/
theorem changed_kernel (B : Form E) (W : Form V) (u : E →ₗ[F] V)
    (h : Alt B) (reg : Function.Injective W)
    (onto : ∀ v, ∃ x ∈ ker B, u x = v)
    (C : Form E) (update : ∀ x y, C x y = B x y + W (u x) (u y)) :
    ker C = ker B ⊓ ker u := by
  ext x
  rw [Submodule.mem_inf,test_zero,test_zero,mem_ker]
  constructor
  · intro hx
    have e : u x = 0 := by
      apply reg
      rw [map_zero]
      apply LinearMap.ext
      intro v
      obtain ⟨y,hy,rfl⟩ := onto v
      have a := hx y
      rw [update,symmetry B h x y,(test_zero B y).mp hy x,zero_add] at a
      exact a
    exact ⟨fun y => by simpa [update,e] using hx y,e⟩
  · rintro ⟨hx,e⟩ y
    simp [update,hx,e]

theorem step_kernel (B : Form E) (W : Form V) (u : E →ₗ[F] V) (p : Y →ₗ[F] E)
    (h : Alt B) (reg : Function.Injective W) (sur : Function.Surjective p)
    (onto : ∀ v, ∃ x ∈ ker B, u x = v)
    (inj : ∀ x ∈ ker B, u x = 0 → x = 0)
    (C : Form Y) (update : ∀ x y, C x y = B (p x) (p y) + W (u (p x)) (u (p y))) :
    ker C = ker p := by
  let D : Form E := B + W.compl₁₂ u u
  have e := changed_kernel B W u h reg onto D (fun _ _ => rfl)
  ext x
  rw [test_zero,mem_ker]
  constructor
  · intro hx
    have hh : p x ∈ ker D := by
      rw [test_zero]
      intro v
      obtain ⟨y,rfl⟩ := sur v
      exact (update x y).symm.trans (hx y)
    rw [e] at hh
    exact inj _ hh.1 hh.2
  · intro he y
    simp [update,he]

theorem block_rank [FiniteDimensional F Y] [FiniteDimensional F E]
    (B : Form E) (W : Form V) (u : E →ₗ[F] V) (p : Y →ₗ[F] E)
    (h : Alt B) (reg : Function.Injective W) (sur : Function.Surjective p)
    (onto : ∀ v, ∃ x ∈ ker B, u x = v)
    (inj : ∀ x ∈ ker B, u x = 0 → x = 0)
    (C : Form Y) (update : ∀ x y, C x y = B (p x) (p y) + W (u (p x)) (u (p y))) :
    rk C = rk B + finrank F (ker B) ∧
      finrank F Y = finrank F E + finrank F (ker p) := by
  have k := step_kernel B W u p h reg sur onto inj C update
  have a := C.finrank_range_add_finrank_ker
  have b := p.finrank_range_add_finrank_ker
  rw [k] at a
  rw [range_eq_top.mpr sur,finrank_top] at b
  exact ⟨(Nat.add_right_cancel (a.trans b.symm)).trans B.finrank_range_add_finrank_ker.symm,b.symm⟩

end Block

end AllGenusCasselsTate
