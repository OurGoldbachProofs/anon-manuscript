import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Genus2.Family

open LinearMap Module

local notation "𝔹" => ZMod 2

/-- Coordinates on six even bits modulo the constant word. -/
abbrev V := Fin 4 → 𝔹
abbrev Word := Fin 6 → 𝔹
abbrev Pair := Fin 2 → 𝔹

def weight : Word →ₗ[𝔹] 𝔹 :=
  { toFun := fun x => ∑ i, x i
    map_add' := fun _ _ => Finset.sum_add_distrib
    map_smul' := by intros; simp [Finset.mul_sum] }

abbrev EvenWords := ker weight

def cut : EvenWords →ₗ[𝔹] V :=
  { toFun := fun x i => x.val (i.castAdd 2) + x.val 5
    map_add' := by intros; ext i; simp; abel
    map_smul' := by intros; ext i; simp [mul_add] }

def binary (x : V) : Word := ![x 0, x 1, x 2, x 3, x 0 + x 1 + x 2 + x 3, 0]

theorem even_binary (x : V) : binary x ∈ EvenWords := by
  rw [mem_ker]
  change (∑ i, binary x i) = 0
  simp [Fin.sum_univ_succ, binary]
  grind

def canon (x : V) : EvenWords := ⟨binary x, even_binary x⟩

theorem cut_canon (x : V) : cut (canon x) = x := by
  funext i
  fin_cases i <;> simp [cut,canon,binary]

theorem normalize (x : EvenWords) (i : Fin 6) : binary (cut x) i = x.val i + x.val 5 := by
  have h : (∑ j, x.val j) = 0 := x.property
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  fin_cases i <;> simp [binary, cut] <;> grind

theorem all_ones (x : EvenWords) : x ∈ ker cut ↔ ∀ i, x.val i = x.val 5 := by
  rw [mem_ker]
  constructor
  · intro h i
    have hi := normalize x i
    rw [h] at hi
    have hz : binary 0 = 0 := by ext j; fin_cases j <;> simp [binary]
    rw [hz] at hi
    exact CharTwo.add_eq_zero.mp hi.symm
  · intro h
    funext i
    change x.val _ + x.val 5 = 0
    exact CharTwo.add_eq_zero.mpr (h _)

def quotient : (EvenWords ⧸ ker cut) ≃ₗ[𝔹] V :=
  cut.quotKerEquivOfSurjective (fun x => ⟨canon x, cut_canon x⟩)

/-- Label pairs correspond to the two finite collisions and the pair (0,∞). -/
def swap : Fin 6 → Fin 6 := ![1,0,5,4,3,2]

theorem swaps : Function.Involutive swap ∧ ∀ i, swap i ≠ i := by
  constructor <;> intro i <;> fin_cases i <;> decide

def τ : V →ₗ[𝔹] V :=
  { toFun := fun x => ![x 1+x 2,x 0+x 2,x 2,x 0+x 1+x 3]
    map_add' := by intros; ext i; fin_cases i <;> simp <;> abel
    map_smul' := by intros; ext i; fin_cases i <;> simp [mul_add] }

theorem induced (x : EvenWords) (i : Fin 4) :
    τ (cut x) i = x.val (swap (i.castAdd 2)) + x.val (swap 5) := by
  have h : (∑ j, x.val j) = 0 := x.property
  simp [Fin.sum_univ_succ] at h
  fin_cases i <;> simp [τ,cut,swap] <;> grind

theorem involutive : Function.Involutive τ := by
  intro x
  ext i
  fin_cases i <;> simp [τ] <;> grind

def N : V →ₗ[𝔹] V := LinearMap.id + τ

def generators : Pair →ₗ[𝔹] V :=
  { toFun := fun x => ![x 0,x 0,0,x 1]
    map_add' := by intros; ext i; fin_cases i <;> simp
    map_smul' := by intros; ext i; fin_cases i <;> simp }

theorem generators_injective : Function.Injective generators := by
  intro x y h
  have hu := congrFun h 0
  have hv := congrFun h 3
  ext i
  fin_cases i
  · exact hu
  · exact hv

def B : Submodule 𝔹 V := LinearMap.range generators

theorem dim_B : finrank 𝔹 B = 2 := by
  rw [B, finrank_range_of_inj generators_injective]
  simp [Pair]

theorem fixed : ker N = B := by
  ext x
  rw [mem_ker]
  constructor
  · intro h
    have hu := congrFun h 0
    have hv := congrFun h 3
    simp [N,τ] at hu hv
    refine ⟨![x 0,x 3], ?_⟩
    ext i
    fin_cases i <;> simp [generators] <;> grind
  · rintro ⟨v,rfl⟩
    ext i
    fin_cases i <;> simp [generators,N,τ] <;> grind

theorem image : LinearMap.range N = B := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    rw [←fixed,mem_ker]
    simp [N,involutive v]
    grind
  · rintro ⟨v,rfl⟩
    refine ⟨![v 1,0,v 0+v 1,0], ?_⟩
    ext i
    fin_cases i <;> simp [N,τ,generators] <;> grind

def pairing (x y : V) := binary x ⬝ᵥ binary y

theorem pairing_quotient (x y : EvenWords) : pairing (cut x) (cut y) = x.val ⬝ᵥ y.val := by
  have hx : (∑ i, x.val i) = 0 := x.property
  have hy : (∑ i, y.val i) = 0 := y.property
  simp only [pairing, dotProduct, normalize, add_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hx,hy, zero_mul, mul_zero, add_zero, zero_add]
  simp [nsmul_eq_mul]
  grind

theorem totally_isotropic {x y : V} (hx : x ∈ B) (hy : y ∈ B) : pairing x y = 0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  simp [pairing, binary, generators, dotProduct, Fin.sum_univ_succ, CharTwo.add_self_eq_zero]

end TwistCompatibility.Genus2.Family
