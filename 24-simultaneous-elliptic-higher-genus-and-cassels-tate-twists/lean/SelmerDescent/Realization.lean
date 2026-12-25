import SelmerDescent.Intervals
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Realization
open Module LinearMap Intervals
attribute [local instance 2000] Module.Flat.self
noncomputable section

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [FiniteDimensional F V] [FiniteDimensional F U]

omit [FiniteDimensional F U] in
lemma lower (B : LinearMap.BilinForm F V) (i : U →ₗ[F] V) (h : ∀ z, B (i z) = 0 → z = 0) :
    finrank F U ≤ rk B := by
  have inj : Function.Injective (LinearMap.comp B i) := ker_eq_bot.mp (ker_eq_bot'.mpr h)
  rw [← finrank_range_of_inj inj]
  exact Submodule.finrank_mono (range_comp_le_range i B)

omit [FiniteDimensional F V] in
lemma upper (B : LinearMap.BilinForm F V) (p : V →ₗ[F] U) (i : U →ₗ[F] V)
    (h : ∀ z, p (i z) = z) (zero : ∀ x y, p x = 0 → p y = 0 → B x y = 0) :
    rk B ≤ 2 * finrank F U := by
  have incl : range B ≤ range (LinearMap.comp B i) ⊔ range p.dualMap := by
    rintro _ ⟨x,rfl⟩
    refine Submodule.mem_sup.mpr ⟨B (i (p x)), ⟨p x,rfl⟩, B (x - i (p x)), ?_, by
      rw [map_sub,add_sub_cancel]⟩
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun y hy => zero _ _ (by rw [map_sub,h,sub_self]) hy
  have x := Submodule.finrank_mono incl
  have y := Submodule.finrank_sup_add_finrank_inf_eq (range (LinearMap.comp B i)) (range p.dualMap)
  have z := p.dualMap.finrank_range_le
  rw [Subspace.dual_finrank_eq] at z
  have w := (LinearMap.comp B i).finrank_range_le
  rw [two_mul]
  exact x.trans ((Nat.le_add_right _ _).trans (y.le.trans (Nat.add_le_add w z)))

variable {n : ℕ}
def block (p q : V →ₗ[F] Vec n) : LinearMap.BilinForm F V :=
  ∑ j, wedge ((proj j).comp p) ((proj j).comp q)

omit [FiniteDimensional F V] in
lemma block_eval (p q : V →ₗ[F] Vec n) (x y : V) :
    block p q x y = ∑ j, (p x j * q y j + q x j * p y j) := by
  simp [block,LinearMap.sum_apply,wedge]

omit [FiniteDimensional F V] in
lemma block_alt (p q : V →ₗ[F] Vec n) : Alt (block p q) := by
  intro x
  simp [block_eval,mul_comm,twice]

lemma block_rank (p q : V →ₗ[F] Vec n) : rk (block p q) ≤ 2*n := by
  have aux (S : Finset (Fin n)) :
      rk (∑ j ∈ S, wedge ((proj j).comp p) ((proj j).comp q)) ≤ 2*S.card := by
    induction S using Finset.induction_on with
    | empty =>
      have e : range (0 : LinearMap.BilinForm F V) = ⊥ := by ext; simp
      rw [Finset.sum_empty,rk,e]
      simp
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      refine (subadd _ _).trans ((Nat.add_le_add (wedge_bound _ _) ih).trans ?_)
      omega
  simpa [block] using aux Finset.univ

abbrev Space (a b c : ℕ) := Vec b × Vec b × (Vec a × Vec a) × Vec c
variable (a b c : ℕ)
local notation "X" => Space a b c
abbrev Inputs (a b c : ℕ) := Dual F (Vec b) × Dual F (Space a b c)

def p : X →ₗ[F] Vec b := fst _ _ _
def q : X →ₗ[F] Vec b := (fst _ _ _).comp (snd _ _ _)
def fixed : X →ₗ[F] Vec a × Vec a := (fst _ _ _).comp ((snd _ _ _).comp (snd _ _ _))
def M := block ((fst _ _ _).comp (fixed a b c)) ((snd _ _ _).comp (fixed a b c))
def f : Inputs a b c →ₗ[F] Dual F X := (p a b c).dualMap.comp (fst _ _ _)
def g : Inputs a b c →ₗ[F] Dual F X := snd _ _ _
def W := directions (f a b c) (g a b c)

theorem dimension : finrank F X = 2*(a+b)+c := by
  simp only [Vec,finrank_prod,finrank_pi,Fintype.card_fin]
  omega

theorem spans : Function.Surjective (g a b c) := fun φ => ⟨(0,φ),rfl⟩

theorem vanish (D : LinearMap.BilinForm F X) (hd : D ∈ W a b c) (x y : X)
    (hx : x.1 = 0) (hy : y.1 = 0) : D x y = 0 := by
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,rfl⟩ := hz
    simp [f,wedge,p,hx,hy]
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul _ _ _ hx => simp [hx]

theorem bound (D : LinearMap.BilinForm F X) (hd : D ∈ W a b c) :
    rk (M a b c + D) ≤ 2*(a+b) := by
  have h := upper D (p a b c) (inl _ _ _) (fun _ => rfl) (vanish a b c D hd)
  rw [finrank_pi,Fintype.card_fin] at h
  rw [mul_add]
  exact (subadd _ _).trans (Nat.add_le_add (block_rank _ _) h)

theorem active : block (p a b c) (q a b c) ∈ W a b c := by
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨(proj j,(proj j).comp (q a b c)),rfl⟩

def small : Vec a × Vec a →ₗ[F] X :=
  (inr _ _ _).comp ((inr _ _ _).comp (inl _ _ _))
def big : (Vec b × Vec b) × Vec a × Vec a →ₗ[F] X :=
  let u : (Vec b × Vec b) × Vec a × Vec a →ₗ[F] Vec b × Vec b := fst _ _ _
  ((fst _ _ _).comp u).prod (((snd _ _ _).comp u).prod ((snd _ _ _).prod 0))

theorem floor_bound (D : LinearMap.BilinForm F X) (hd : D ∈ W a b c) :
    2*a ≤ rk (M a b c + D) := by
  have h : ∀ z, (M a b c + D) (small a b c z) = 0 → z = 0 := by
    intro z hz
    have e (y : Vec a × Vec a) := DFunLike.congr_fun hz (small a b c y)
    have e' (y : Vec a × Vec a) : ∑ j, (z.1 j * y.2 j + z.2 j * y.1 j) = 0 := by
      have eq := e y
      rw [LinearMap.add_apply,LinearMap.add_apply,vanish a b c D hd _ _ rfl rfl,add_zero] at eq
      exact (block_eval _ _ _ _).symm.trans eq
    apply Prod.ext
    · ext i
      simpa [Pi.single_apply] using e' (0,Pi.single i 1)
    · ext i
      simpa [Pi.single_apply] using e' (Pi.single i 1,0)
  simpa [finrank_prod,Vec,two_mul] using lower _ _ h

set_option maxHeartbeats 800000 in
theorem ceiling_bound :
    2*(a+b) ≤ rk (M a b c + block (p a b c) (q a b c)) := by
  have h : ∀ z, (M a b c + block (p a b c) (q a b c)) (big a b c z) = 0 → z = 0 := by
    intro z hz
    have eq (y : (Vec b × Vec b) × Vec a × Vec a) :
        (∑ j, (z.2.1 j * y.2.2 j + z.2.2 j * y.2.1 j)) +
        (∑ j, (z.1.1 j * y.1.2 j + z.1.2 j * y.1.1 j)) = 0 := by
      have e := DFunLike.congr_fun hz (big a b c y)
      rw [LinearMap.add_apply,LinearMap.add_apply,M,block_eval,block_eval] at e
      exact e
    apply Prod.ext <;> apply Prod.ext
    · ext i
      simpa [Pi.single_apply] using eq ((0,Pi.single i 1),0)
    · ext i
      simpa [Pi.single_apply] using eq ((Pi.single i 1,0),0)
    · ext i
      simpa [Pi.single_apply] using eq (0,0,Pi.single i 1)
    · ext i
      simpa [Pi.single_apply] using eq (0,Pi.single i 1,0)
  have e := lower _ _ h
  rw [finrank_prod,finrank_prod,finrank_prod] at e
  simp only [Vec,finrank_pi,Fintype.card_fin] at e
  omega

theorem realize (j : ℕ) :
    (∃ D ∈ W a b c, rk (M a b c + D) = 2*j) ↔ a ≤ j ∧ j ≤ a+b := by
  constructor
  · rintro ⟨D,hd,h⟩
    have := floor_bound a b c D hd
    have := bound a b c D hd
    omega
  rintro ⟨lo,hi⟩
  exact no_gaps _ _ _ (block_alt _ _) _ (active a b c) j
    ((block_rank _ _).trans (by omega)) ((by omega : 2*j ≤ 2*(a+b)).trans (ceiling_bound a b c))

end
end SelmerDescent.Realization
