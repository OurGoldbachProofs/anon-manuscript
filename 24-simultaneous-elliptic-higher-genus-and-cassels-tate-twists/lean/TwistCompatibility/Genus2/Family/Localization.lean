import TwistCompatibility.Genus2.Curves.Obstruction

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH

open Module LinearMap

local notation "𝔹" => ZMod 2

/-- The four branch coordinates in basis order 3, 8, 1, 4.
The first two directions belong to the fixed plane. -/
def sourceBasis : ((Fin 2 → 𝔹) × (Fin 2 → 𝔹)) ≃ₗ[𝔹] (Fin 4 → 𝔹) where
  toFun x := ![x.1 0+x.2 0, x.1 0, x.2 1, x.1 1]
  invFun y := (![y 1,y 3], ![y 0+y 1,y 2])
  left_inv := by intro x; ext j <;> fin_cases j <;> simp; grind
  right_inv := by intro y; ext j; fin_cases j <;> simp; grind
  map_add' := by intro x y; ext j; fin_cases j <;> simp; abel
  map_smul' := by intro c x; ext j; fin_cases j <;> simp [mul_add]

theorem generators_basis (x y : Fin 2 → 𝔹) :
    sourceBasis (x,y) =
      x 0 • bits 4 3 + x 1 • bits 4 8 + (y 0 • bits 4 1 + y 1 • bits 4 4) := by
  have h3 : bits 4 3 = ![1,1,0,0] := by ext i; fin_cases i <;> rfl
  have h8 : bits 4 8 = ![0,0,0,1] := by ext i; fin_cases i <;> rfl
  have h1 : bits 4 1 = ![1,0,0,0] := by ext i; fin_cases i <;> rfl
  have h4 : bits 4 4 = ![0,0,1,0] := by ext i; fin_cases i <;> rfl
  rw [h3,h8,h1,h4]
  ext i
  fin_cases i <;> simp [sourceBasis]

variable {ι : Type} [Fintype ι]

/-- The coefficient of the j-th square-class digit in the i-th source column
is applied equally to both branch vectors. -/
def localize (p : Place) (c : ι → ℕ → 𝔹) (a b : ℕ) : Restricted ι →ₗ[𝔹] Local p where
  toFun x := ∑ i, ∑ j : Fin (p.h/2), c i j.val •
    (x i 0 • bits (2*p.h) (a <<< (4*j.val)) + x i 1 • bits (2*p.h) (b <<< (4*j.val)))
  map_add' := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, add_smul, smul_add]
    abel
  map_smul' := by
    intro r x
    simp only [RingHom.id_apply, Finset.smul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm r, smul_add r, mul_smul, mul_smul]

theorem fixed_localization (p : Place) (c : ι → ℕ → 𝔹) (x : Restricted ι) :
    localize p c 3 8 x ∈ fixed p := by
  change (∑ i, ∑ j : Fin (p.h/2), c i j.val •
    (x i 0 • bits (2*p.h) (3 <<< (4*j.val)) + x i 1 • bits (2*p.h) (8 <<< (4*j.val)))) ∈ fixed p
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    apply row_mem
    exact List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,by simp⟩
  · apply Submodule.smul_mem
    apply row_mem
    exact List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,by simp⟩

/-- The full four-coordinate localization followed by reduction modulo each local basis. -/
def descentMap (P : ι → Place) (c : ι → ι → ℕ → 𝔹) :=
  LinearMap.pi fun i => (allowed (P i)).mkQ.comp
    ((localize (P i) (c i) 3 8).coprod (localize (P i) (c i) 1 4))

theorem map_bound (P : ι → Place) (r s : ι) (a b : Fin 2)
    (hr : P r = .real a) (hs : P s = .three b) (c : ι → ι → ℕ → 𝔹) :
    2 ≤ finrank 𝔹 (ker (descentMap P c)) := by
  let f := fun i => (localize (P i) (c i) 3 8).codRestrict (fixed (P i))
    (fixed_localization (P i) (c i))
  let g := fun i => localize (P i) (c i) 1 4
  have he : descentMap P c = system P f g := by
    apply LinearMap.ext
    intro x
    funext i
    simp [descentMap,system,equations,f,g]
  rw [he]
  exact dimension P r s a b hr hs f g

end TwistCompatibility.Genus2.Curves.CurveH
