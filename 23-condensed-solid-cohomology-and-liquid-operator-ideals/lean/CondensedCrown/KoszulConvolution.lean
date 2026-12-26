import CondensedZenith.KoszulPoint

/-! Finite coefficient formula for arbitrary formal multipliers, including both
variables in each tail. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb

variable {X : A} {p : ℕ}

def multiply (u : ℕ → (X ⟶ X)) : productSpace X ⟶ productSpace X :=
  assemble fun n => ∑ i ∈ Finset.range (n+1), coord X (n-i) ≫ u i

lemma read_product (u : ℕ → (X ⟶ X)) (n : ℕ) :
    multiply u ≫ coord X n = ∑ i ∈ Finset.range (n+1), coord X (n-i) ≫ u i :=
  assemble_coord _ _

lemma triangle_swap {G : Type*} [AddCommMonoid G] (n : ℕ) (f : ℕ → ℕ → G) :
    (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1), f i j) =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1), f j i := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_nbij' (fun a => ⟨a.2,a.1⟩) (fun a => ⟨a.2,a.1⟩) ?_ ?_
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
  all_goals
    rintro ⟨i,j⟩
    simp only [Finset.mem_sigma,Finset.mem_range]
    omega

lemma multiply_commute (a b : ℕ → (X ⟶ X)) (h : ∀ i j, a i ≫ b j = b j ≫ a i) :
    multiply a ≫ multiply b = multiply b ≫ multiply a := by
  apply Pi.hom_ext
  intro n
  change _ ≫ coord X n = _ ≫ coord X n
  rw [Category.assoc,Category.assoc,read_product,read_product,
    Preadditive.comp_sum,Preadditive.comp_sum]
  simp only [← Category.assoc,read_product,Preadditive.sum_comp]
  rw [triangle_swap n (fun i j => (coord X (n-i-j) ≫ a j) ≫ b i)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Category.assoc,Category.assoc,h,Nat.sub_right_comm]

lemma scalar_commute (a : ℕ → (X ⟶ X)) (f : X ⟶ X) (h : ∀ i, a i ≫ f = f ≫ a i) :
    multiply a ≫ powerFunctor.map f = powerFunctor.map f ≫ multiply a := by
  apply Pi.hom_ext
  intro n
  change _ ≫ coord X n = _ ≫ coord X n
  rw [Category.assoc,power_coord,Category.assoc,← Category.assoc,read_product,
    Preadditive.sum_comp,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc,h,← Category.assoc (powerFunctor.map f),power_coord,Category.assoc]

lemma variable_commute (a : ℕ → (X ⟶ X)) :
    shiftRight X ≫ multiply a = multiply a ≫ shiftRight X := by
  apply Pi.hom_ext
  rintro (_ | n)
  · change _ ≫ coord X 0 = _ ≫ coord X 0
    rw [Category.assoc,Category.assoc,shift_zero,comp_zero,read_product,
      Finset.sum_range_one,Nat.sub_zero,← Category.assoc,shift_zero,zero_comp]
  change _ ≫ coord X (n+1) = _ ≫ coord X (n+1)
  rw [Category.assoc,Category.assoc,shift_succ,read_product,read_product,
    Preadditive.comp_sum,Finset.sum_range_succ _ (n+1),Nat.sub_self,
    ← Category.assoc (shiftRight X),shift_zero,zero_comp,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show n+1-i = n-i+1 by have := Finset.mem_range.mp hi; omega,
    ← Category.assoc,shift_succ]

lemma power_commute (a : ℕ → (X ⟶ X)) (d : ℕ) :
    shiftIter X d ≫ multiply a = multiply a ≫ shiftIter X d := by
  induction d with
  | zero => erw [shiftIter,Category.id_comp]
  | succ d ih =>
    rw [shiftIter,Category.assoc,variable_commute,← Category.assoc,ih,Category.assoc]

abbrev Series (p : ℕ) := ℕ → ℕ → (Adic p ⟶ Adic p)

def action (a : Series p) : plane p ⟶ plane p := multiply fun i => multiply (a i)

theorem actions_commute (hp : 2 ≤ p) (a b : Series p) : action a ≫ action b = action b ≫ action a :=
  multiply_commute _ _ fun _ _ => multiply_commute _ _ fun _ _ => coefficients_commute hp _ _

lemma actionX (a : Series p) (d : ℕ) : xShift p d ≫ action a = action a ≫ xShift p d :=
  power_commute _ _

lemma actionY (a : Series p) (e : ℕ) : action a ≫ yShift p e = yShift p e ≫ action a :=
  scalar_commute _ _ fun i => (power_commute (a i) e).symm

def horizontal (d : ℕ) (a : Series p) : plane p ⟶ plane p := xShift p d + p • action a

def vertical (e : ℕ) (b : Series p) : plane p ⟶ plane p := yShift p e + p • action b

theorem pair_commute (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    horizontal d a ≫ vertical e b = vertical e b ≫ horizontal d a := by
  have h : xShift p d ≫ yShift p e = yShift p e ≫ xShift p d := shift_natural _ _
  simp only [horizontal,vertical,Preadditive.add_comp,Preadditive.comp_add,
    Preadditive.nsmul_comp,Preadditive.comp_nsmul,smul_add,h,actionX,actionY,actions_commute hp a b]
  abel

end CondensedCrown.Weierstrass
