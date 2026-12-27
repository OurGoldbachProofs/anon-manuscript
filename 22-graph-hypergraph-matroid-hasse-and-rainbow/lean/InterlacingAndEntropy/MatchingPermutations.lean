module
public import InterlacingAndEntropy.MatchingDeletion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching

open Finset Equiv Equiv.Perm
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {S : Finset V} {v u : V} {π : Perm V}

/-- Permutations supported on disjoint graph edges inside S. -/
def pairs (S : Finset V) : Finset (Perm V) := by
  classical
  exact univ.filter fun π => ∀ x, π x ≠ x → x ∈ S ∧ G.Adj x (π x) ∧ π (π x) = x

theorem mem_pairs : π ∈ pairs G S ↔
    ∀ x, π x ≠ x → x ∈ S ∧ G.Adj x (π x) ∧ π (π x) = x := by
  classical
  simp [pairs]

theorem drop_fixed : π ∈ pairs G (S.erase v) ↔ π ∈ pairs G S ∧ π v = v := by
  rw [mem_pairs, mem_pairs]
  constructor
  · intro h
    exact ⟨fun x hx => ⟨mem_of_mem_erase (h x hx).1,(h x hx).2⟩,
      by_contra fun hv => notMem_erase _ _ (h v hv).1⟩
  · rintro ⟨h,hv⟩ x hx
    exact ⟨Finset.mem_erase.mpr ⟨fun eq => hx (eq.symm ▸ hv), (h x hx).1⟩,(h x hx).2⟩

theorem join_pair (hv : v ∈ S) (hu : u ∈ nbr G S v)
    (hπ : π ∈ pairs G ((S.erase v).erase u)) :
    π * swap v u ∈ pairs G S ∧ (π * swap v u) v = u := by
  obtain ⟨⟨h,hv'⟩,hu'⟩ := (drop_fixed G).mp hπ |>.imp_left (drop_fixed G).mp
  obtain ⟨hS,ha⟩ := (mem_nbr G).mp hu
  have hvu : (π * swap v u) v = u := by simp [hu']
  have huv : (π * swap v u) u = v := by simp [hv']
  refine ⟨(mem_pairs G).mpr ?_,hvu⟩
  intro x hx
  by_cases hvx : x = v
  · subst x
    rw [hvu]
    exact ⟨hv,ha,huv⟩
  by_cases hux : x = u
  · subst x
    rw [huv]
    exact ⟨hS,ha.symm,hvu⟩
  rw [mul_apply,swap_apply_of_ne_of_ne hvx hux] at hx ⊢
  obtain ⟨hm,had,hi⟩ := (mem_pairs G).mp h x hx
  have hv₁ : π x ≠ v := by rwa [← hv', ne_eq, π.injective.eq_iff]
  have hu₁ : π x ≠ u := by rwa [← hu', ne_eq, π.injective.eq_iff]
  rw [mul_apply,swap_apply_of_ne_of_ne hv₁ hu₁]
  exact ⟨hm,had,hi⟩

theorem cut_pair (h : π ∈ pairs G S) (htu : π v = u) (hn : u ≠ v) :
    π * swap v u ∈ pairs G ((S.erase v).erase u) := by
  have hi := ((mem_pairs G).mp h v (htu.symm ▸ hn)).2.2
  rw [htu] at hi
  rw [drop_fixed, drop_fixed]
  refine ⟨⟨(mem_pairs G).mpr ?_, by simp [hi]⟩, by simp [htu]⟩
  intro x hx
  have hvx : x ≠ v := by rintro rfl; simp [hi] at hx
  have hux : x ≠ u := by rintro rfl; simp [htu] at hx
  rw [mul_apply,swap_apply_of_ne_of_ne hvx hux] at hx ⊢
  obtain ⟨hm,had,hi'⟩ := (mem_pairs G).mp h x hx
  have hv₁ : π x ≠ v := by rwa [← hi, ne_eq, π.injective.eq_iff]
  have hu₁ : π x ≠ u := by rwa [← htu, ne_eq, π.injective.eq_iff]
  rw [mul_apply,swap_apply_of_ne_of_ne hv₁ hu₁]
  exact ⟨hm,had,hi'⟩

theorem moved (h : π ∈ pairs G S) (hn : π v ≠ v) : π v ∈ nbr G S v := by
  obtain ⟨_,ha,hi⟩ := (mem_pairs G).mp h v hn
  have hn' : π (π v) ≠ π v := π.injective.ne hn
  exact (mem_nbr G).mpr ⟨((mem_pairs G).mp h (π v) hn').1,ha⟩

variable {R : Type} [CommRing R] (B : Matrix V V R)

def contribution (S : Finset V) (π : Perm V) : R :=
  ((sign π : ℤ) : R) * ∏ i ∈ S, B (π i) i

theorem joined_contribution (hv : v ∈ S) (hu : u ∈ nbr G S v)
    (hπ : π ∈ pairs G ((S.erase v).erase u)) (hB : ∀ x y, G.Adj x y → B y x * B x y = 1) :
    contribution B S (π * swap v u) = -contribution B ((S.erase v).erase u) π := by
  obtain ⟨⟨_,hv'⟩,hu'⟩ := (drop_fixed G).mp hπ |>.imp_left (drop_fixed G).mp
  obtain ⟨hs,ha⟩ := (mem_nbr G).mp hu
  have hm := Finset.mem_erase.mpr ⟨ha.ne.symm,hs⟩
  have hp : ∏ i ∈ (S.erase v).erase u, B ((π * swap v u) i) i =
      ∏ i ∈ (S.erase v).erase u, B (π i) i := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨hiu,hiv⟩ := Finset.mem_erase.mp hi
    rw [mul_apply,swap_apply_of_ne_of_ne (Finset.mem_erase.mp hiv).1 hiu]
  rw [contribution, ← mul_prod_erase _ _ hv, ← mul_prod_erase _ _ hm, hp,
    mul_apply,swap_apply_left,hu',mul_apply,swap_apply_right,hv',
    ← mul_assoc (B u v), hB v u ha, sign_mul,sign_swap ha.ne]
  simp [contribution]

/-- The surviving Leibniz terms satisfy exactly the deletion recurrence. -/
theorem pair_sum (z : R) (hdiag : ∀ v, B v v = z)
    (hB : ∀ x y, G.Adj x y → B y x * B x y = 1) (S : Finset V) :
    ∑ π ∈ pairs G S, contribution B S π = value G S z := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · have hp : pairs G ∅ = {1} := by
        ext π
        rw [mem_pairs,mem_singleton]
        exact ⟨fun h => Perm.ext fun x => by_contra fun hx =>
          notMem_empty x (h x hx).1, by rintro rfl; simp⟩
      simp [hp, contribution]
    have he : (pairs G S).filter (fun π => π v = v) = pairs G (S.erase v) := by
      ext π
      exact mem_filter.trans (drop_fixed G).symm
    have hed : ∀ u ∈ nbr G S v, (S.erase v).erase u ⊂ S := by
      intro u _
      exact (erase_subset _ _).trans_ssubset (erase_ssubset hv)
    rw [← sum_filter_add_sum_filter_not _ (fun π => π v = v), he, deletion G hv,
      ← ih _ (erase_ssubset hv), mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · apply sum_congr rfl
      intro π hπ
      rw [contribution,← mul_prod_erase _ _ hv,((drop_fixed G).mp hπ).2,hdiag,contribution]
      ring
    · rw [sum_congr rfl (g := fun u =>
          -(∑ π ∈ pairs G ((S.erase v).erase u), contribution B ((S.erase v).erase u) π))
          (fun u hu => congrArg Neg.neg (ih _ (hed u hu)).symm)]
      simp_rw [← sum_neg_distrib]
      symm
      rw [sum_sigma']
      apply sum_bij (fun p _ => p.2 * swap v p.1)
      · rintro ⟨u,π⟩ h
        obtain ⟨hu,hπ⟩ := mem_sigma.mp h
        obtain ⟨hj,he⟩ := join_pair G hv hu hπ
        exact mem_filter.mpr ⟨hj,he.trans_ne ((mem_nbr G).mp hu).2.ne.symm⟩
      · rintro ⟨u,π⟩ h₁ ⟨w,σ⟩ h₂ eq
        obtain ⟨hu,hπ⟩ := mem_sigma.mp h₁
        obtain ⟨hw,hσ⟩ := mem_sigma.mp h₂
        change π * swap v u = σ * swap v w at eq
        have hu' : (π * swap v u) v = u := (join_pair G hv hu hπ).2
        have hw' : (σ * swap v w) v = w := (join_pair G hv hw hσ).2
        rw [eq,hw'] at hu'
        subst w
        have hh := mul_right_cancel eq
        subst σ
        rfl
      · intro π hπ
        obtain ⟨hπ,hn⟩ := mem_filter.mp hπ
        refine ⟨⟨π v, π * swap v (π v)⟩,
          mem_sigma.mpr ⟨moved G hπ hn,cut_pair G hπ rfl hn⟩, ?_⟩
        simp [mul_assoc]
      · rintro ⟨u,π⟩ h
        obtain ⟨hu,hπ⟩ := mem_sigma.mp h
        exact (joined_contribution G B hv hu hπ hB).symm

end InterlacingAndEntropy.Matching
