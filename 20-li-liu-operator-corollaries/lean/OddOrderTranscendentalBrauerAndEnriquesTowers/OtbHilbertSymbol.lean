import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbHilbertWords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Hilbert reciprocity and the Hasse product for rational diagonal forms. -/

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Hilbert

def symbol (v : ℕ) (x y : ℚˣ) : ℤ :=
  evaluate (fun p => evaluate (fun q => entry p q v) y) x

def places (x : ℚˣ) : Finset ℕ := insert 0 (insert 2 (word x).toFinset)

theorem row_square (v : ℕ) (y : ℚˣ) (p : ℕ) (hp : Generator p) :
    evaluate (fun q => entry p q v) y * evaluate (fun q => entry p q v) y = 1 :=
  evaluate_sq (fun _ hq => mul_self_eq_one_iff.mpr (entry_sign hp hq v)) y

theorem symbol_sign (v : ℕ) (x y : ℚˣ) : symbol v x y = 1 ∨ symbol v x y = -1 :=
  mul_self_eq_one_iff.mp (evaluate_sq (row_square v y) x)

theorem product_exchange (xs ys : List ℕ) (f : ℕ → ℕ → ℤ) :
    (xs.map fun p => (ys.map fun q => f p q).prod).prod =
      (ys.map fun q => (xs.map fun p => f p q).prod).prod := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    symm
    apply List.prod_eq_one
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.prod_cons,List.prod_map_mul,ih]

theorem symbol_comm (v : ℕ) (x y : ℚˣ) : symbol v x y = symbol v y x := by
  unfold symbol evaluate
  rw [product_exchange (word x) (word y) (fun p q => entry p q v)]
  congr 1
  exact List.map_congr_left fun q _ => congrArg List.prod
    (List.map_congr_left fun p _ => entry_comm p q v)

theorem symbol_mul_left (v : ℕ) (x y z : ℚˣ) :
    symbol v (x*y) z = symbol v x z * symbol v y z :=
  evaluate_mul (row_square v z) x y

theorem symbol_mul_right (v : ℕ) (x y z : ℚˣ) :
    symbol v x (y*z) = symbol v x y * symbol v x z := by
  rw [symbol_comm, symbol_mul_left, symbol_comm v y, symbol_comm v z]

theorem symbol_square_class (v : ℕ) (x y r s : ℚˣ) :
    symbol v (x*r^2) (y*s^2) = symbol v x y := by
  rw [sq,sq,symbol_mul_left,symbol_mul_left,
    mul_self_eq_one_iff.mpr (symbol_sign v r _),mul_one,symbol_mul_right,
    symbol_mul_right,mul_self_eq_one_iff.mpr (symbol_sign v x s),mul_one]

theorem prod_evaluate (x : ℚˣ) (S : Finset ℕ) (f : ℕ → ℕ → ℤ)
    (h : ∀ p ∈ word x, ∏ v ∈ S, f p v = 1) :
    ∏ v ∈ S, evaluate (fun p => f p v) x = 1 := by
  unfold evaluate
  generalize word x = l at *
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons,Finset.prod_mul_distrib,
      h p List.mem_cons_self,one_mul]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem word_place (x : ℚˣ) {p : ℕ} (hp : p ∈ word x) : p ∈ places x := by
  simp [places,hp]

theorem reciprocity (x y : ℚˣ) (S : Finset ℕ)
    (hx : places x ⊆ S) (hy : places y ⊆ S) : ∏ v ∈ S, symbol v x y = 1 := by
  refine prod_evaluate x S (fun p v => evaluate (fun q => entry p q v) y) fun p hp => ?_
  refine prod_evaluate y S (entry p) fun q hq => ?_
  exact prod_entry (hx (by simp [places])) (hy (by simp [places]))
    (generator_mem x hp) (generator_mem y hq) (hx (word_place x hp)) (hy (word_place y hq))

theorem reciprocity_union (x y : ℚˣ) : ∏ v ∈ places x ∪ places y, symbol v x y = 1 :=
  reciprocity x y _ Finset.subset_union_left Finset.subset_union_right

theorem outside (x y : ℚˣ) (v : ℕ) (h : v ∉ places x ∪ places y) :
    symbol v x y = 1 := by
  have e := reciprocity x y (insert v (places x ∪ places y))
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  rwa [Finset.prod_insert h, reciprocity_union, mul_one] at e

variable {n : ℕ}

def hasseWitt (v : ℕ) (a : Fin n → ℚˣ) : ℤ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, symbol v (a i) (a j)

def hassePlaces (a : Fin n → ℚˣ) : Finset ℕ := Finset.univ.biUnion (fun i => places (a i))

theorem hasse_product (a : Fin n → ℚˣ) (S : Finset ℕ)
    (h : hassePlaces a ⊆ S) : ∏ v ∈ S, hasseWitt v a = 1 := by
  have h' (i : Fin n) : places (a i) ⊆ S := by
    intro p hp
    exact h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩)
  unfold hasseWitt
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Finset.prod_comm]
  exact Finset.prod_eq_one fun j _ => reciprocity _ _ S (h' i) (h' j)

theorem hasse_sign (v : ℕ) (a : Fin n → ℚˣ) : hasseWitt v a = 1 ∨ hasseWitt v a = -1 := by
  apply Int.isUnit_iff.mp
  apply isUnit_of_dvd_one
  rw [← hasse_product a (insert v (hassePlaces a)) (Finset.subset_insert _ _)]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)

end Hilbert
end OddOrderTranscendentalBrauerAndEnriquesTowers
