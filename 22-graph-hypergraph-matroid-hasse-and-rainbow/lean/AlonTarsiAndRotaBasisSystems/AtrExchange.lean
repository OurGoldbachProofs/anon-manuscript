import AlonTarsiAndRotaBasisSystems.AtrParity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr

variable {I J : Type*} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

theorem eps_right (f : I → I) (r : Equiv.Perm I) :
    eps (f ∘ r) = (Equiv.Perm.sign r : ℤ) * eps f := by
  simpa only [eps, Matrix.submatrix_submatrix, Function.id_comp, Int.cast_id]
    using Matrix.det_permute r ((1 : Matrix I I ℤ).submatrix f id)

theorem eps_left (f : I → I) (r : Equiv.Perm I) :
    eps (r ∘ f) = (Equiv.Perm.sign r : ℤ) * eps f := by
  by_cases h : Function.Bijective f
  · let e := Equiv.ofBijective f h
    change eps (r * e : Equiv.Perm I) = (Equiv.Perm.sign r : ℤ) * eps e
    rw [eps_perm, eps_perm, map_mul, Units.val_mul]
  have hn : ¬ Function.Bijective (r ∘ f) := fun hc => h
    (Finite.injective_iff_bijective.mp (fun _ _ hxy => hc.1 (congrArg r hxy)))
  rw [eps_zero h, eps_zero hn, mul_zero]

namespace Exchange

/-- Each row permutes its individually labelled occurrences, even at repeated values. -/
noncomputable def term (L : I → J → I) (σ : I → Equiv.Perm J) :=
  ∏ j, eps (fun i => L i (σ i j))

noncomputable def total (L : I → J → I) : ℤ := ∑ σ, term L σ

def trade (L : I → J → I) (i k : I) (x t : J) (a : I) (b : J) :=
  if a = i ∧ b = t then L k x else if a = k ∧ b = x then L i t else L a b

end Exchange
end Atr

namespace Atr.Exchange
variable {I J : Type*} [DecidableEq I] [DecidableEq J]
variable (i k : I) (x : J)

def mate (σ : I → Equiv.Perm J) : J := σ i ((σ k).symm x)

def flip (z : (I → Equiv.Perm J) × J) : (I → Equiv.Perm J) × J :=
  (Function.update z.1 i (Equiv.swap (mate i k x z.1) z.2 * z.1 i), mate i k x z.1)

theorem mate_flip (h : i ≠ k) (σ : I → Equiv.Perm J) (t : J) :
    mate i k x (flip i k x (σ,t)).1 = t := by
  simp [flip, mate, Function.update_of_ne h.symm]

theorem flip_twice (h : i ≠ k) : Function.Involutive (flip i k x) := by
  rintro ⟨σ,t⟩
  apply Prod.ext
  · change Function.update _ i (Equiv.swap (mate i k x (flip i k x (σ,t)).1)
      (mate i k x σ) * _) = σ
    rw [mate_flip i k x h, Equiv.swap_comm t]
    simp [flip, ← mul_assoc]
  exact mate_flip i k x h σ t

variable [Fintype I] [Fintype J]

theorem switched (L : I → J → I) (h : i ≠ k) (σ : I → Equiv.Perm J) (t : J)
    (ht : t ≠ mate i k x σ) :
    term (trade L i k x (mate i k x σ)) (flip i k x (σ,t)).1 =
      - term (trade L i k x t) σ := by
  let c := (σ k).symm x
  let f := fun j a => trade L i k x t a (σ a j)
  let g := fun j a => trade L i k x (mate i k x σ) a ((flip i k x (σ,t)).1 a j)
  unfold mate at ht
  have main : g c = f c ∘ Equiv.swap i k := by
    funext a
    by_cases hai : a = i
    · subst a
      simp [g, f, flip, c, trade, mate, ht, h, h.symm]
    by_cases hak : a = k
    · subst a
      simp [g, f, flip, c, trade, mate, ht.symm, h, h.symm]
    simp [g, f, flip, trade, Equiv.swap_apply_of_ne_of_ne hai hak, hai, hak]
  have rest (j : J) (hj : j ≠ c) : g j = f j := by
    funext a
    by_cases hai : a = i
    · subst a
      have hn : σ i j ≠ mate i k x σ := fun e => hj ((σ i).injective e)
      by_cases he : σ i j = t
      · subst t
        simp [g, f, flip, trade]
      simp [g, f, flip, trade, Equiv.swap_apply_of_ne_of_ne hn he, hn, he, h]
    by_cases hak : a = k
    · subst a
      have hn : σ k j ≠ x := fun e => hj ((σ k).eq_symm_apply.mpr e)
      simp [g, f, flip, trade, hn, h.symm]
    simp [g, f, flip, trade, hai, hak]
  change (∏ j, eps (g j)) = - ∏ j, eps (f j)
  rw [Fintype.prod_eq_mul_prod_compl c, Fintype.prod_eq_mul_prod_compl c (fun j => eps (f j)),
    main, eps_right, Equiv.Perm.sign_swap h]
  have eq : (∏ j ∈ {c}ᶜ, eps (g j)) =
      ∏ j ∈ {c}ᶜ, eps (f j) := by
    exact Finset.prod_congr rfl fun j hj => congrArg eps (rest _ (by simpa using hj))
  rw [eq]
  simp

theorem aligned (L : I → J → I) (h : i ≠ k) (σ : I → Equiv.Perm J) :
    term (trade L i k x (mate i k x σ)) σ = -term L σ := by
  let c := (σ k).symm x
  let f := fun j a => L a (σ a j)
  let g := fun j a => trade L i k x (mate i k x σ) a (σ a j)
  have main : g c = f c ∘ Equiv.swap i k := by
    funext a
    by_cases hai : a = i
    · subst a; simp [g, f, trade, c, mate]
    by_cases hak : a = k
    · subst a; simp [g, f, trade, c, mate, h.symm]
    simp [g, f, trade, Equiv.swap_apply_of_ne_of_ne hai hak, hai, hak]
  have rest (j : J) (hj : j ≠ c) : g j = f j := by
    have hn : σ i j ≠ mate i k x σ := fun e => hj ((σ i).injective e)
    have hx : σ k j ≠ x := fun e => hj ((σ k).eq_symm_apply.mpr e)
    funext a
    by_cases hai : a = i
    · subst a; simp [g, f, trade, hn, h]
    by_cases hak : a = k
    · subst a; simp [g, f, trade, hx, h.symm]
    simp [g, f, trade, hai, hak]
  change (∏ j, eps (g j)) = - ∏ j, eps (f j)
  rw [Fintype.prod_eq_mul_prod_compl c, Fintype.prod_eq_mul_prod_compl c (fun j => eps (f j)),
    main, eps_right, Equiv.Perm.sign_swap h]
  have eq : (∏ j ∈ {c}ᶜ, eps (g j)) =
      ∏ j ∈ {c}ᶜ, eps (f j) := by
    exact Finset.prod_congr rfl fun j hj => congrArg eps (rest _ (by simpa using hj))
  rw [eq]
  simp

/-- A labelled form of the one-against-a-row Garnir relation.
The coincident position contributes the negative of the original term.
The other positions cancel under an explicit involution. -/
theorem garnir (L : I → J → I) (h : i ≠ k) :
    (∑ t, total (trade L i k x t)) = -total L := by
  let F := fun z : (I → Equiv.Perm J) × J =>
    term (trade L i k x z.2) z.1 + if z.2 = mate i k x z.1 then term L z.1 else 0
  have he (z : (I → Equiv.Perm J) × J) : F (flip i k x z) = -F z := by
    obtain ⟨σ,t⟩ := z
    unfold F
    rw [mate_flip i k x h]
    change term _ _ + (if mate i k x σ = t then _ else _) = -(_ + if t = _ then _ else _)
    by_cases ht : t = mate i k x σ
    · subst t
      simp [flip, show Equiv.refl J = (1 : Equiv.Perm J) from rfl, aligned i k x L h]
    rw [ite_eq_right (Ne.symm ht), ite_eq_right ht, add_zero, add_zero]
    exact switched i k x L h σ t ht
  have hz : ∑ z, F z = 0 := by
    have heq := Fintype.sum_bijective _ (flip_twice i k x h).bijective
      (fun z => - F z) F (fun z => (he z).symm)
    rw [Finset.sum_neg_distrib] at heq
    omega
  rw [Fintype.sum_prod_type] at hz
  simp only [F, Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hz
  rw [Finset.sum_comm] at hz
  exact eq_neg_of_add_eq_zero_left hz

end Atr.Exchange
