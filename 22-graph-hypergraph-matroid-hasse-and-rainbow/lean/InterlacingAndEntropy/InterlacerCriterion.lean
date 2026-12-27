module
public import InterlacingAndEntropy.RootWindows
public import InterlacingAndEntropy.MatchingSelection

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Interlacing

open Finset Polynomial Matching
variable {d : ℕ} {I : Type} [Fintype I]

def RealRooted (d : ℕ) (p : ℝ[X]) := ∃ y : Fin d → ℝ, Monotone y ∧ p = monicList y

def liftList (y : Fin d → ℝ) : ℂ[X] := ∏ j, (X - C (y j : ℂ))

theorem lift_map (y : Fin d → ℝ) : (monicList y).map Complex.ofRealHom = liftList y := by
  simp [monicList, liftList, Polynomial.map_prod]

theorem lift_monic (y : Fin d → ℝ) : (liftList y).Monic :=
  monic_prod_X_sub_C (fun j => (y j : ℂ)) _

theorem lift_roots (y : Fin d → ℝ) :
    (liftList y).roots = univ.val.map (fun j => (y j : ℂ)) := by
  simpa only [liftList, Finset.prod, Multiset.map_map, Function.comp_def] using
    roots_multiset_prod_X_sub_C (univ.val.map (fun j => (y j : ℂ)))

theorem lift_split (y : Fin d → ℝ) : RealSplit (liftList y) := by
  intro z hz
  have h := (mem_roots (lift_monic y).ne_zero).mpr hz
  rw [lift_roots] at h
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h
  rfl

theorem lift_count (y : Fin d → ℝ) (x : ℝ) :
    above (liftList y).roots x = #{j | x < y j} := by
  rw [above, lift_roots, Multiset.filter_map, Multiset.card_map]
  simp [Finset.card, Finset.filter_val]

omit [Fintype I] in
theorem necessity (r : I → Fin d → ℝ) (hr : ∀ i, Monotone (r i))
    (h : ∀ i j, Compatible (liftList (r i)) (liftList (r j))) : Weak r := by
  intro j k hj a b
  by_contra! hn
  let x := r b k
  have hh := (h a b).above_le (lift_monic _) (lift_monic _) (lift_split _) (lift_split _)
    (by simp [liftList]) x
  rw [lift_count, lift_count] at hh
  have hl : #(Ici j) ≤ #{i | x < r a i} := card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, hn.trans_le (hr a (mem_Ici.mp hi))⟩
  have hu : #{i | x < r b i} ≤ #(Ioi k) := card_le_card fun i hi =>
    mem_Ioi.mpr (lt_of_not_ge fun h' => ((mem_filter.mp hi).2).not_ge (hr b h'))
  rw [Fin.card_Ici] at hl
  rw [Fin.card_Ioi] at hu
  omega

theorem equivalence (r : I → Fin d → ℝ) (hr : ∀ i, Monotone (r i)) :
    Weak r ↔ ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → RealRooted d (mix r w) := by
  classical
  constructor
  · intro h w hw he
    obtain ⟨y, hy, eq, _⟩ := selection r h w hw he
    exact ⟨y, hy, eq⟩
  intro h
  refine necessity r hr ?_
  intro i j a b ha hb hab z hz
  let w (k : I) := (if i = k then a else 0) + (if j = k then b else 0)
  obtain ⟨y, _, he⟩ := h w (fun k => by unfold w; split_ifs <;> positivity)
    (by simp [w, sum_add_distrib, hab])
  have e : mix r w = C a * monicList (r i) + C b * monicList (r j) := by
    simp [mix, w, add_mul, sum_add_distrib, apply_ite C, ite_mul]
  rw [e] at he
  have he' := congrArg (Polynomial.map Complex.ofRealHom) he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, lift_map,
    Complex.ofRealHom_eq_coe] at he'
  have hn := (lift_split y).upper_ne z hz
  rwa [← he', eval_add, eval_C_mul, eval_C_mul] at hn

end InterlacingAndEntropy.Interlacing
