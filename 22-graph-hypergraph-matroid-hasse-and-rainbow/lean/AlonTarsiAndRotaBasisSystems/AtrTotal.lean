import AlonTarsiAndRotaBasisSystems.AtrExchange
import AlonTarsiAndRotaBasisSystems.AtrDriskoPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Exchange

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem identical (L : I → J → I) (i k : I) (x t : J) (h : L i t = L k x) :
    trade L i k x t = L := by
  funext a b
  unfold trade
  split
  · next ha => rw [ha.1, ha.2, h]
  split
  · next ha => rw [ha.1, ha.2, h]
  rfl

variable [Fintype I] [Fintype J]

theorem colorTotal (I : Type*) [DecidableEq I] [Fintype I] :
    total (fun _ : I => fun j : I => j) = symbolSum I := by
  classical
  have ht : total (fun _ : I => fun j : I => j) =
      ∑ σ : {s : I → Equiv.Perm I // Latin s}, term (fun _ j => j) σ.val := by
    rw [total, ← Finset.sum_subtype (Finset.univ.filter Latin) (by simp) (term (fun _ j => j))]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hs h => ?_).symm
    have hn : ¬ Latin s := fun hl => h (Finset.mem_filter.mpr ⟨hs,hl⟩)
    unfold Latin at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (eps_zero hi)
  rw [ht, symbol_subtype]
  let e : Equiv.Perm {s : I → Equiv.Perm I // Latin s} :=
    Function.Involutive.toPerm transposeLatin
      (fun _ => Subtype.ext (funext fun _ => Equiv.ext fun _ => rfl))
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  rw [term, polarity_val]
  exact Finset.prod_congr rfl fun j _ => eps_perm ((e σ).val j)

theorem monoTotal (I J : Type*) [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] :
    total (fun i : I => fun _ : J => i) =
      (Nat.factorial (Fintype.card J) : ℤ) ^ Fintype.card I := by
  have he : eps (fun i : I => i) = 1 :=
    (eps_perm (Equiv.refl I)).trans (by simp)
  simp [total, term, he, Fintype.card_perm]

/-- Isotopies of repeated labels. No sign bookkeeping is needed in even width. -/
theorem relabel (he : Even (Fintype.card J)) (L M : I → J → I)
    (r c : Equiv.Perm I) (p : I → Equiv.Perm J)
    (h : ∀ i j, M (r i) (p i j) = c (L i j)) : total L = total M := by
  let e : Equiv.Perm (I → Equiv.Perm J) :=
    (Equiv.mulLeft p).trans (Equiv.arrowCongr r (Equiv.refl _))
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  have ht (j : J) :
      eps (fun a => M a (e σ a j)) =
        ((Equiv.Perm.sign r.symm : ℤ) * (Equiv.Perm.sign c : ℤ)) *
          eps (fun a => L a (σ a j)) := by
    have hf : (fun a => M a (e σ a j)) =
        (c ∘ (fun a => L a (σ a j))) ∘ r.symm := by
      funext a
      have ha := h (r.symm a) (σ (r.symm a) j)
      rw [Equiv.apply_symm_apply] at ha
      exact ha
    rw [hf, eps_right, eps_left, mul_assoc]
  unfold term
  simp_rw [ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Units.val_mul,
    Drisko.sign_even he, one_mul]

/-- A two-row witness is fatal in odd width, even for arbitrary repeated labels. -/
theorem odd_wall (L : I → J → I) (ho : Odd (Fintype.card J)) (i k : I)
    (h : i ≠ k) (p : Equiv.Perm J) (hp : ∀ j, L i j = L k (p j)) : total L = 0 := by
  let r := Equiv.swap i k
  let q := fun a => if a = i then p else if a = k then p.symm else (1 : Equiv.Perm J)
  let e : Equiv.Perm (I → Equiv.Perm J) :=
    (Equiv.mulLeft q).trans (Equiv.arrowCongr r (Equiv.refl _))
  have hq (a : I) (j : J) : L (r a) (q a j) = L a j := by
    by_cases hai : a = i
    · subst a; simp [r, q, hp]
    by_cases hak : a = k
    · subst a; simpa [r, q, h.symm] using (hp (p.symm j))
    simp [r, q, hai, hak, Equiv.swap_apply_of_ne_of_ne hai hak]
  have ha : total L = - total L := by
    rw [total, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    have ht (j : J) :
        eps (fun a => L a (e σ a j)) = -eps (fun a => L a (σ a j)) := by
      have hf : (fun a => L a (e σ a j)) = (fun a => L a (σ a j)) ∘ r.symm := by
        funext a
        have ha := hq (r.symm a) (σ (r.symm a) j)
        rw [Equiv.apply_symm_apply] at ha
        exact ha
      rw [hf, eps_right, Equiv.Perm.sign_symm, Equiv.Perm.sign_swap h]
      simp
    unfold term
    simp_rw [ht, Finset.prod_neg, Finset.card_univ, ho.neg_one_pow, neg_one_mul, neg_neg]
  omega

end Atr.Exchange
