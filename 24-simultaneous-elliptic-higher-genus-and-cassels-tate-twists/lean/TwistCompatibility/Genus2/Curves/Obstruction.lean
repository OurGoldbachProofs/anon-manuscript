import TwistCompatibility.Genus2.Curves.Margins
import TwistCompatibility.Genus2.Curves.Descent
import TwistCompatibility.Genus2.Reduction

namespace TwistCompatibility.Genus2.Curves.CurveH

open Module Submodule LinearMap

noncomputable section

local notation "𝔹" => ZMod 2
abbrev Local (p : Place) := Fin (2*p.h) → 𝔹

def fixed (p : Place) : Submodule 𝔹 (Local p) := rowSpace _ p.B
def allowed (p : Place) : Submodule 𝔹 (Local p) := rowSpace _ p.L

theorem valuation_bijective {L : List ℕ} (h : projectionOK L = true) :
    Function.Bijective (matrix 4 (L.map (· >>> 4))).mulVecLin := by
  simp only [projectionOK, Bool.and_eq_true, beq_iff_eq, bounded_spec] at h
  have hs : Function.Surjective (matrix 4 (L.map (· >>> 4))).mulVecLin := by
    apply (Matrix.mulVec_surjective_iff_rank_eq_card (M := matrix 4 (L.map (· >>> 4)))).mpr
    rw [← rank_eq _ _ h.1.2, h.2, Fintype.card_fin, List.length_map, h.1.1]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [h.1.1])).mpr hs, hs⟩

theorem delete_good (i : Fin 128) :
    Function.Bijective (matrix 4 ((freshRows i.val).map (· >>> 4))).mulVecLin :=
  valuation_bijective (ramified.1 i)

theorem delete_old (p : ℕ) (hp : p ∈ [5,11,61]) (i : Fin 2) :
    Function.Bijective (matrix 4 ((torsion p (2+i.val)).map (· >>> 4))).mulVecLin :=
  valuation_bijective (ramified.2 p hp i)

theorem surplus_exact (p : Place) :
    finrank 𝔹 (fixed p) = p.h ∧ finrank 𝔹 (allowed p) = p.h ∧
    finrank 𝔹 (fixed p ⊓ allowed p : Submodule 𝔹 (Local p)) = p.h / 2 + p.e := by
  have h := checked p
  simp only [Place.checked, Bool.and_eq_true, beq_iff_eq, bounded_spec] at h
  have hb := h.1.1.1
  have h1 := h.1.1.2
  have h2 := h.1.2
  have h3 := h.2
  rw [rank_span _ _ (fun x hx => hb x (List.mem_append_left _ hx))] at h1
  rw [rank_span _ _ (fun x hx => hb x (List.mem_append_right _ hx))] at h2
  rw [rank_span _ _ hb] at h3
  have hs : rowSpace (2*p.h) (p.B ++ p.L) = fixed p ⊔ allowed p := by
    have he : {x | x ∈ p.B ++ p.L} = {x | x ∈ p.B} ∪ {x | x ∈ p.L} := by ext; simp
    rw [rowSpace, he, Set.image_union, Submodule.span_union]
    rfl
  rw [hs] at h3
  have hr := (fixed p).finrank_sup_add_finrank_inf_eq (allowed p)
  have he : p.h = 2 * (p.h / 2) := by cases p <;> simp [Place.h]
  change finrank 𝔹 (fixed p) = p.h at h1
  change finrank 𝔹 (allowed p) = p.h at h2
  refine ⟨h1,h2, ?_⟩
  rw [h1,h2] at hr
  apply Nat.add_left_cancel (n := finrank 𝔹 (fixed p ⊔ allowed p : Submodule 𝔹 (Local p)))
  rw [hr, add_comm _ p.e, ← add_assoc, h3]
  omega

def equations (p : Place) := (allowed p).mkQ.comp (fixed p).subtype

theorem imposed (p : Place) :
    finrank 𝔹 (LinearMap.range (equations p)) + p.e = p.h / 2 := by
  have h := quotientRank (fixed p) (allowed p)
  rw [(surplus_exact p).2.2, (surplus_exact p).1] at h
  have he : p.h = 2 * (p.h / 2) := by cases p <;> simp [Place.h]
  rw [equations, LinearMap.range_comp, Submodule.range_subtype]
  omega

def cost (p : Place) : ℕ := finrank 𝔹 (LinearMap.range (equations p))

theorem at_most_two (p : Place) : cost p ≤ 2 := by
  unfold cost
  have h := imposed p
  cases p <;> simp only [Place.e,Place.h] at h <;> omega

variable {ι : Type} [Fintype ι]

theorem budget (P : ι → Place) (r s : ι) (a b : Fin 2)
    (hr : P r = .real a) (hs : P s = .three b) :
    (∑ i, cost (P i)) + 2 ≤ Fintype.card ι * 2 := by
  classical
  have hne : r ≠ s := by intro h; rw [h, hs] at hr; contradiction
  have hh (i : ι) : cost (P i) + (if i = r then 1 else 0) + (if i = s then 1 else 0) ≤ 2 := by
    by_cases hi : i = r
    · subst i
      have h := imposed (.real a)
      simp only [Place.e,Place.h] at h
      rw [hr]
      simp [cost, hne]
      omega
    by_cases hj : i = s
    · subst i
      have h := imposed (.three b)
      simp only [Place.e,Place.h] at h
      rw [hs]
      simp [cost, hi]
      omega
    simpa [hi,hj] using at_most_two (P i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simpa [Finset.sum_add_distrib, add_assoc] using h

abbrev Restricted (ι : Type) := ι → Fin 2 → 𝔹

/-- Any localization on the fixed plane, with arbitrary extra equations on its complement. -/
def system (P : ι → Place) (f : ∀ i, Restricted ι →ₗ[𝔹] fixed (P i))
    (g : ∀ i, Restricted ι →ₗ[𝔹] Local (P i)) :=
  LinearMap.pi fun i => (equations (P i) ∘ₗ f i).coprod ((allowed (P i)).mkQ ∘ₗ g i)

theorem dimension (P : ι → Place) (r s : ι) (a b : Fin 2)
    (hr : P r = .real a) (hs : P s = .three b)
    (f : ∀ i, Restricted ι →ₗ[𝔹] fixed (P i))
    (g : ∀ i, Restricted ι →ₗ[𝔹] Local (P i)) :
    2 ≤ finrank 𝔹 (LinearMap.ker (system P f g)) := by
  let inst (i : ι) : AddCommGroup ↥(equations (P i)).range := inferInstance
  let inst2 (i : ι) : Module 𝔹 ↥(equations (P i)).range := inferInstance
  let M := LinearMap.pi fun i => (equations (P i)).rangeRestrict ∘ₗ f i
  let L := LinearMap.inl 𝔹 (Restricted ι) (Restricted ι)
  have hm : (LinearMap.ker M).map L ≤ LinearMap.ker (system P f g) := by
    rintro _ ⟨x,hx,rfl⟩
    have hz := LinearMap.mem_ker.mp hx
    rw [LinearMap.mem_ker]
    funext i
    have hi := congrArg (fun y => (y i).val) hz
    simpa [system, L, M] using hi
  have hu := Submodule.finrank_mono hm
  have hi : Function.Injective L := by
    intro x y h
    exact congrArg Prod.fst h
  have hker := restrictedRank L (LinearMap.ker M)
  rw [LinearMap.ker_eq_bot.mpr hi, inf_bot_eq, finrank_bot, add_zero] at hker
  rw [hker] at hu
  have hv := Submodule.finrank_le (LinearMap.range M)
  have hf (i : ι) : Module.Free 𝔹 ↥(equations (P i)).range := inferInstance
  have hfi (i : ι) : Module.Finite 𝔹 ↥(equations (P i)).range := inferInstance
  rw [Module.finrank_pi_fintype] at hv
  have h := budget P r s a b hr hs
  unfold cost at h
  have hdim := M.finrank_range_add_finrank_ker
  have hrest : finrank 𝔹 (Restricted ι) = Fintype.card ι * 2 := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hrest] at hdim
  omega

end
end TwistCompatibility.Genus2.Curves.CurveH
