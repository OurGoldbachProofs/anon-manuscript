import TensorRigidity.Filtration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Chart
open Minor Finset Matrix
open scoped Classical

variable {K E ι : Type} [Field K] {s b d : ℕ}

def minDegree (B : Fin b → Matrix (Fin s) (Fin s) K) (u : Fin s) : ℕ :=
  if h : ∃ m : ℕ, MvPolynomial.X u ^ m ∈ Ideal.span (Set.range (quad ∘ B)) then
    Nat.find h else 0

def indexBound (K : Type) [Field K] [Fintype K] (s b : ℕ) : ℕ :=
  univ.sup fun B : Fin b → Matrix (Fin s) (Fin s) K =>
    univ.sup fun u => minDegree B u

def powerBound (K : Type) [Field K] [Fintype K] (s b : ℕ) :=
  if s = 2 then 2 else exponent (indexBound K s b) s (s-1)

theorem uniform_power [Fintype K] (B : Fin b → Matrix (Fin s) (Fin s) K) (u : Fin s)
    (hp : MvPolynomial.X u ^ d ∈ Ideal.span (Set.range (quad ∘ B))) :
    MvPolynomial.X u ^ indexBound K s b ∈ Ideal.span (Set.range (quad ∘ B)) := by
  have hd : minDegree B u ≤ indexBound K s b :=
    (le_sup (f := minDegree B) (mem_univ u)).trans
      (le_sup (f := fun B => univ.sup (minDegree B)) (mem_univ B))
  have he : ∃ m : ℕ, MvPolynomial.X u ^ m ∈ Ideal.span (Set.range (quad ∘ B)) := ⟨d,hp⟩
  rw [minDegree, dite_eq_left he] at hd
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk, pow_add]
  exact Ideal.mul_mem_right _ _ (Nat.find_spec he)

theorem uniform_nil [Fintype K] {R : Type} [CommRing R] (f : K →+* R)
    (B : Fin b → Matrix (Fin s) (Fin s) K) (u : Fin s)
    (hB : ∀ x, (∀ k, B k *ᵥ x = 0) → x = 0)
    (hp : MvPolynomial.X u ^ d ∈ Ideal.span (Set.range (quad ∘ B))) (hu : u.val = 0)
    (Y : Matrix ι (Fin s) R) (hb : ∀ k i j, pair f (B k) (Y i) (Y j) = 0) :
    Ideal.span (Set.range (fun i => Y i u)) ^ (powerBound K s b + 1) = ⊥ := by
  unfold powerBound
  split
  · rename_i h
    subst s
    have eu : u = 0 := Fin.ext hu
    subst u
    exact binary_cube f B hB 0 Y hb (Pencil.binary_cubic B hp) (Fintype.card_fin 2)
  · simpa only [Fintype.card_fin] using nilpotence f B hB u Y hb (uniform_power B u hp)

theorem stage_twist (y : ι → E → K) (g : K ≃+* K) (f : E → K) (h : f ∈ stage y) :
    (fun x => g (f x)) ∈ stage (fun i x => g (y i x)) := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    apply Submodule.subset_span
    refine ⟨j, ?_⟩
    funext r
    cases j <;> simp
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (g a) hx

theorem stage_eq [Fintype E] [Fintype K] (y : ι → E → K) (g : K ≃+* K)
    (h : ∀ i, (fun x => g (y i x)) ∈ stage y) :
    stage y = stage (fun i x => g (y i x)) := by
  have inc : stage (fun i x => g (y i x)) ≤ stage y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | none => exact one_stage _
    | some i => exact h _
  let a : stage y → stage y := fun f => ⟨fun x => g (f.val x), inc (stage_twist y g _ f.property)⟩
  have ha : Function.Injective a := fun _ _ e =>
    Subtype.ext (funext fun x => g.injective (congrFun (congrArg Subtype.val e) x))
  refine le_antisymm ?_ inc
  intro f hf
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective ha ⟨f,hf⟩
  exact (show (fun x => g (v.val x)) = f from congrArg Subtype.val hv) ▸ stage_twist y g _ v.property

theorem chart_count [Fintype K] [Fintype E] [Fintype ι] (y : ι → E → K)
    (hy : Function.Injective fun t => fun i => y i t)
    (Y : ι → Fin s → E → K) (u : Fin s) (hu : u.val = 0) (hc : ∀ i, Y i u = y i)
    (hY : ∀ i a, Y i a ∈ stage y)
    (B : Fin b → Matrix (Fin s) (Fin s) K)
    (hB : ∀ x, (∀ k, B k *ᵥ x = 0) → x = 0)
    (hp : MvPolynomial.X u ^ d ∈ Ideal.span (Set.range (quad ∘ B)))
    (hb : ∀ k i j, pair (algebraMap K (E → K)) (B k) (Y i) (Y j) ∈ stage y) :
    Fintype.card E ≤ (Fintype.card ι + powerBound K s b).choose (powerBound K s b) := by
  apply card_of_stage y hy
  apply drop
  have e : (fun i => grid y Y hY i u) =
      (fun i => symbol y (tag y (y i) (coord_stage y i))) := by
    funext i
    exact congrArg (symbol y) (Subtype.ext (congrArg (fun v => Polynomial.C v * Polynomial.X) (hc i)))
  rw [← e]
  exact uniform_nil _ B u hB hp hu _ (fun k i j => quadratic_drop y Y hY _ i j (hb k i j))

end TensorRigidity.Chart
